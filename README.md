# Pure exponential periods with 34 subtractions

**Literature update · 24 December 2026.** [Yanbang Liang, version 3](https://doi.org/10.5281/zenodo.24786705), reports log₂(period)/maximum move tending to 1/3 for a 670-move construction. The corresponding limit here is 1/192. The features of this construction are 34 moves, 33 fixed, and an exact least period starting at heap zero. The rate comparison in the original review concerns only the formulas listed there.

[中文摘要](CHINESE.md) · [Proof and theorem map](PROOF.md) · [Prior work](PRIORITY.md) · [Lean transcript](verification.txt)

A fixed list of **33 moves** and a single varying move produce an exponential least outcome period starting at heap zero. For one member there is also a matching inverse result. **No other move set with fewer than 34 elements reproduces even its first 2,100 outcomes.**

## The family

One heap, normal play. A move subtracts a listed positive integer no larger than the heap. A player with no move loses. There is no prescribed seed. For each integer $n\ge 2$ take the following fixed set and adjoin $M=192n-120$.

~~~text
1   2   6   7   8   9  15  23  28  33  37
42  50  51  63  71  73  75  79  82  87 104
110 117 118 119 130 133 137 141 169 186 191
~~~

The largest move is $M$. The least positive period of the loss indicator is

$$p=192n\,2^n=(M+120)\,2^{(M+120)/192}.$$

It holds from the first heap. Every eventual period, after discarding any finite prefix, is a multiple of $p$. See [`exponential`](Counter/Period.lean#L99) and [`rate`](Counter/Bounds.lean#L11).

| $n$ | $M$ | Least outcome period | First periodic heap |
|---:|---:|---:|---:|
| 2 | 264 | 1,536 | 0 |
| 10 | 1,800 | 1,966,080 | 0 |

Both rows are [Lean specializations](Counter/Bounds.lean#L49). For $n=2$, [`Inverse.minimum`](Counter/Inverse.lean#L107) permits **any** finite set of distinct positive replacement moves, with no upper bound on their sizes. Agreement at heaps $0,\ldots,2099$ forces at least 34 moves. Matching the period length alone imposes no such requirement in this theorem.

## What this changes

| Construction | Fixed + varying | Least outcome period | Certified starting point |
|---|---:|---:|---:|
| [Earlier one-variable design](https://github.com/QingCaiA/exponential-subtraction-games/tree/ad3057ff0dc2b79323733e33cbe0d8c95f11f41f) | 2,189 + 1 | $2456n\,2^n$ | 0 |
| [September 2026 design](https://github.com/karthiksrikumar/Exponential-Periods-in-Finite-Subtraction-Games/tree/5aff770bff04ac742df31e17f5fda0deecbfac04) | 23 + 3 | $260n\,2^n$ | at most 260 |
| This family | 33 + 1 | $192n\,2^n$ | 0 |

The September project already establishes ordinary exponential periods with fewer moves. Its paper also reports a width-240 design with 28 moves. Here the exponent as a function of the maximum move has denominator 192, while only one move varies. **The five-move question remains open in this work.** The inverse theorem concerns one particular word. It provides no universal lower bound on the number of moves needed for exponential growth.

* [`all_sizes`](Counter/Extension.lean#L67) gives every fixed cardinality $m\ge34$ with one varying move and the same outcomes for $n\ge m-32$.
* [`joint_growth`](Counter/SG.lean#L43) gives simultaneous violations of every polynomial envelope for the outcome and Sprague–Grundy periods of the 34-move family. [`sg_divides`](Counter/SG.lean#L31) gives divisibility. The exact Grundy period and its onset are undetermined here.

## Reproduce the verification

Use Lean 4.36.0 with its bundled Std and `leanchecker`, and Node.js 20 or later. There are no external Lean or npm dependencies.

~~~sh
git clone https://github.com/QingCaiA/compact-subtraction-games.git
cd compact-subtraction-games
node verify.mjs
~~~

The [verifier](verify.mjs) builds a fresh copy of the sources sequentially with warnings as errors, checks [the audit](Audit.lean) against the public theorem inventory, checks the reported axiom dependencies and runs `leanchecker --fresh -v Counter.Extension`. Use `node verify.mjs --record` to regenerate [the record](verification.txt), including normalized hashes, versions, types and exit codes. Search programs are unnecessary. Lean checks both the layout and the inverse certificate from the game rules.

AI-assisted research note and formalization prepared with OpenAI Codex, 12 December 2026. No claim of peer review or worldwide priority.
