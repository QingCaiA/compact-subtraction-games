// Node 20+ and the pinned Lean distribution. No package installation.
import { readFileSync, writeFileSync, mkdirSync, mkdtempSync, readdirSync } from 'node:fs';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { join, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = dirname(fileURLToPath(import.meta.url));
const read = path => readFileSync(join(root, path), 'utf8').replace(/\r\n/g,'\n');
const sha = s => createHash('sha256').update(s).digest('hex');
const modules = [
  'PureGame/Basic.lean',
  ...['Digits','Game','Layout','Rules','Period','Growth','Bounds',
      'Mex','SG','Data','Prefix','Inverse','Extension'].map(s => 'Counter/' + s + '.lean')
];
for (const dir of ['PureGame','Counter']) {
  const files = readdirSync(join(root,dir)).filter(x => x.endsWith('.lean'));
  if (files.length !== modules.filter(x => x.startsWith(dir+'/')).length)
    throw Error('Check module inventory in '+dir);
}
const names = [];
for (const path of modules) {
  const ns = [];
  const s = read(path);
  if (/\b(sorry|admit|axiom|native_decide|sorryAx|run_tac|ofReduceBool|unsafe|extern|implemented_by|trustCompiler|ofReduceNat)\b/.test(s))
    throw Error('Unexpected construct in ' + path);
  for (const line of s.split('\n')) {
    if (line.startsWith('namespace ')) ns.push(line.split(' ')[1]);
    if (line.startsWith('end ') && ns.pop() !== line.split(' ')[1]) throw Error(line);
    if (line.startsWith('theorem ')) names.push([...ns,line.split(' ')[1]].join('.'));
  }
  if (ns.length) throw Error(path);
}
const audit = 'import Counter.Extension\n\n' + names.map(n => '#check ' + n + '\n#print axioms ' + n + '\n').join('\n');
if (process.argv.includes('--make-audit')) {
  writeFileSync(join(root,'Audit.lean'),audit);
  console.log('Wrote Audit.lean for', names.length, 'theorems');
  process.exit(0);
}
if (read('Audit.lean') !== audit) throw Error('Update Audit.lean using node verify.mjs --make-audit');
const build = mkdtempSync(join(root, '.build-'));
mkdirSync(join(build,'PureGame'));
mkdirSync(join(build,'Counter'));
const log = [];
function emit(s) {
  s = s.replaceAll(build,'<build>').replace(/\r\n/g,'\n').trimEnd();
  if (s.length) { log.push(s); console.log(s); }
}
function run(cmd, ...args) {
  emit('$ ' + [cmd,...args].join(' '));
  const result = spawnSync(cmd,args,{cwd:build,encoding:'utf8',maxBuffer:64*1024*1024,
    env:{...process.env,LEAN_NUM_THREADS:'1',LEAN_PATH:build,LEAN_SRC_PATH:build}});
  if (result.error) throw result.error;
  emit(result.stdout); emit(result.stderr);
  emit('exit ' + result.status);
  if (result.status !== 0) throw Error(cmd);
  return result.stdout.replace(/\r\n/g,'\n');
}
emit('Counter | clean source build, LEAN_PATH=<build> | ' + new Date().toISOString());
emit('Node ' + process.version + ' on ' + process.platform + ' ' + process.arch);
for (const path of ['lean-toolchain',...modules,'Audit.lean','verify.mjs']) {
  const s = read(path);
  emit(sha(s) + '  ' + path);
  writeFileSync(join(build,path),s);
}
if (!run('lean','--version').includes('version 4.36.0,')) throw Error('Toolchain mismatch');
for (const f of modules) run('lean','-j1','-DwarningAsError=true','-o',f.replace(/lean$/,'olean'),f);
const out = run('lean','-j1','-DwarningAsError=true','Audit.lean');
const seen = new Set();
const deps = new Set();
for (const match of out.matchAll(/'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/g)) {
  seen.add(match[1]);
  if (match[2]) for (const x of match[2].split(',')) deps.add(x.trim());
}
for (const n of names) if (!seen.has(n)) throw Error('Missing axiom report for ' + n);
for (const x of deps) if (!['propext','Quot.sound','Classical.choice'].includes(x)) throw Error(x);
emit('Checked ' + names.length + ' public theorem reports. Union: ' + [...deps].sort().join(', '));
run('leanchecker','--fresh','-v','Counter.Extension');
emit('PASS | ' + modules.length + ' modules + Audit.lean + fresh kernel replay');
if (process.argv.includes('--record')) writeFileSync(join(root,'verification.txt'),log.join('\n')+'\n');
