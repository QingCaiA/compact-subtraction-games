# From the legal options to the least period

The notation below follows the Lean files. The main theorem uses a list with a proof of no repetitions. Throughout, a bit equal to one means **losing for the next player**. Every heap is determined by smaller heaps via NOR. [`plays` and `unique`](Counter/Game.lean) connect the recursive function `loss` with this option rule, so it suffices to prove the rule for a proposed sequence.

## 1. A pulse without an initial seed

Cut the heaps into rows of width 192. Let $t$ be the row index. Write $L_d f(t)=f(t-d)$ if $d\le t$ and zero otherwise. Define

$$P(t)=[n\mid t],\qquad R(t)=\neg P(t+1).$$

The key two equations are

$$P=\neg L_1 R,\qquad R=\neg L_{n-1}P.$$

At $t=0$ the first equation gives one. Before $n-1$ the second gives one. Thereafter the second equation compares arguments differing by $n$. Also $P(t)$ implies $R(t)$ for $n\ge2$. The proofs are [`pulse_eq`, `rest_eq` and `spaced`](Counter/Digits.lean#L162). Two short inversions copy the pulse before the long move reads it. The other use of the same long move reads the previous word's digit.

## 2. A serial increment

Let $B$ be the output bit, $H$ the outgoing carry, $X=L_n B$ and $C=P\lor L_1H$. [`serial`](Counter/Digits.lean#L190) computes $B=X\mathbin{\mathrm{xor}} C$ and $H=X\land C$ by recursion on the row. At a frame boundary the pulse forces the incoming carry to one. At the remaining rows the previous carry passes through.

Within a frame of $n$ rows the identity $B+2H=X+C$ telescopes after weighting row $j$ by $2^j$. Dropping the overflow gives addition of one modulo $2^n$. The initial delayed input word is zero. [`words`](Counter/Digits.lean#L211) states that frame $k$ stores $(k+1)\bmod 2^n$, low bit first. [`signals_repeat`](Counter/Digits.lean#L216) proves that $P,R,X,C$ repeat after $n2^n$ rows, including the first one. In particular, the pulse masks any incoming overflow at the wrap.

## 3. The complete layout

In row $t$, [`showRow`](Counter/Layout.lean#L45) assigns the following bits. The fixed anchors are columns $0,3,13,16,30,47,57,83,96,127$, all equal to one. Every unlisted column is zero.

| Column | Bit | Relevant earlier signals |
|---:|---|---|
| 27 | $P$ | $R$ one row back |
| 35 | $\neg P$ | column 27 |
| 43 | $P$ | column 35 |
| 115 | $R$ | column 43 at delay $n-1$ |
| 61 | $\neg X$ | column 181 at delay $n$ |
| 69 | $X\land\neg C$ | columns 61 and 27, previous carry |
| 173 | $\neg X\land\neg C$ | columns 69 and 43, previous carry |
| 179 | $H$ | columns 61 and 69 |
| 181 | $B$ | columns 173 and 179 |

For the subtraction $192n-120$, the landing column is $i+120$ when this is less than 192. Otherwise it is $i+120-192$ and the delay drops to $n-1$. Thus 61 reads 181, and 115 reads 43. A fixed step stays in the current row or goes one row back. The table lists the logic only. The proof must also handle every unintended landing, every zero and all illegal moves.

[`table`](Counter/Layout.lean#L95) checks **both** a lower and an upper estimate for the existence of a losing option. Current-row landings use the displayed bits. For the preceding row the bounds agree on the carry and the look-ahead signal. Elsewhere the lower estimate uses guaranteed anchors and the upper estimate allows all live columns. An absent previous row is empty. For each of the two long delays the bounds agree at the observed column and otherwise range from zero to the full live support. The initial row and the implication $P\Rightarrow R$ are explicit hypotheses. The certificate evaluates the bounds for every column and every allowed Boolean input by kernel reduction.

[`land`, `short_ok` and `long_ok`](Counter/Rules.lean) put the actual legal options between these estimates by arithmetic on natural heaps. Both estimates equal the complement of the proposed bit. [`pattern_rules` and `actual`](Counter/Rules.lean#L137) then identify the pattern with the game. This lets the proof use a smaller support with overlapping differences and redundant inputs.

## 4. Forcing every factor

[`pure_period`](Counter/Period.lean#L39) transfers row repetition to heaps. Now let $d$ be any eventual period. Shift a sufficiently late row by $d$. Its anchors must still land on live columns. The finite check `rigid` allows only the zero residue for such a shift. Hence $192\mid d$ by [`alignment`](Counter/Period.lean#L50). Reading column 27 forces $n\mid d/192$. Reading the word at column 181 forces $2^n\mid d/(192n)$. [`forced`](Counter/Period.lean#L61) combines the three arguments and [`exponential`](Counter/Period.lean#L99) includes positivity, the exact count, the fixed maximum, the game rules, heap zero and the full tail quantifier.

## 5. Inverse certificate for the first member

The target is agreement with the **values** on a finite interval, with no restriction on the largest competing move.

1. [`bits_eq` and `bits_ok`](Counter/Prefix.lean#L10) check a bitmap for heaps 0 through 2099 against `loss (moves 2)`, using the proved row formula. There are no set bits beyond this interval.
2. A step between two losing heaps in this prefix contradicts the rules of every matching game. [`diff_ok`](Counter/Prefix.lean#L32) checks the difference calculation by shifts and bitwise OR.
3. Each selected winning heap $i$ needs a subtraction to a smaller loss $k$. [`demands`](Counter/Prefix.lean#L40) checks that $i-k$ is either forbidden or in the recorded list for $i$. Only containment is needed. [`necessary`](Counter/Inverse.lean#L9) converts this to a hitting requirement on the competing moves.
4. [The finite plan](Counter/Data.lean) begins at heap 79 with alternatives 63 and 79. At a branch the proof removes one occurrence of the chosen move and retains all requirements it cannot meet. A leaf lists untouched heaps with pairwise disjoint candidate sets. Each such heap requires a distinct remaining move. [`pack` and `sound`](Counter/Inverse.lean#L32) justify this search principle for arbitrary remaining lists. [`verified`](Counter/Inverse.lean#L97) checks the entire plan by reduction.
5. [`minimum`](Counter/Inverse.lean#L107) combines the bound with the 34-element witness. It concerns this one prefix. No assertion is made about the shortest possible prefix, uniqueness of the witness, all $n$, or other sequences having the same period.

## 6. Consequences and scope

* [`rate` and `conjecture_one`](Counter/Bounds.lean#L11) give $2^M\le p^{192}$ and $p\le 2^M$ at unbounded maxima. [`growth`](Counter/Growth.lean) and [`no_polynomial`](Counter/Bounds.lean#L39) quantify over every natural $C,d,N$ and give $M\ge N$ with every positive outcome period on a tail greater than $CM^d$.
* [`Mex`](Counter/Mex.lean) proves existence and eventual periodicity of the usual mex sequence. [`sg_rules`, `sg_divides`, `original_sg` and `joint_growth`](Counter/SG.lean) project its zeros onto losses, prove divisibility and give simultaneous growth for the original 34-move family.
* [`gap` and `unchanged`](Counter/Extension.lean) use the absence of adjacent live columns. Adding $192j+1$ for $1\le j\le m-34$ cannot connect two losses. [`all_sizes`](Counter/Extension.lean#L67) ensures the added moves are distinct, fixed before choosing $n$, and smaller than the variable maximum for $n\ge m-32$. This extension concerns outcomes.

## Provenance

The version used as a starting point is [`ad3057ff`](https://github.com/QingCaiA/exponential-subtraction-games/tree/ad3057ff0dc2b79323733e33cbe0d8c95f11f41f). The option definitions, arithmetic of binary windows, general tail lemmas, growth estimates, mex existence, SG projection and verification script reuse or adapt that development. The pulse, compact layout and its bounds, row interpretation, anchor synchronization, prefix data and inverse proof are specific to this repository. No source or compiled dependency from the September project is needed.

A search over positions and anchors, followed by a covering search over possible steps, produced the finite design. The inverse data came from a separate search over losing differences and disjoint candidate lists. The released data are the witnesses used by Lean. Reproduction uses neither optimizer, any search optimality assumption, nor a simulation transcript.
