# Myerson’s semi-magic-square problem over $\mathbb F_3$

**Project Lead: Yinhang Lu — University of California, Berkeley**

We establish Gerry Myerson’s conjectured upper bound on permutation-matrix support for semi-magic squares over $\mathbb F_3$ and determine the optimal worst-case asymptotic leading constant of $4/3$.

The principal mathematical results are formally verified in Lean 4. This repository provides the mathematical proofs, formalizations, exhaustive order-four computations, and reproducible verification instructions.

An order-$n$ matrix over $\mathbb F_3$ is **semi-magic** if every row and every column has the same sum $s$. Write $\beta(A)$ for the minimum number of distinct permutation matrices with nonzero coefficients in a representation of $A$ over $\mathbb F_3$. This agrees with Myerson’s integer-coefficient formulation for equality modulo $3$, since the coefficients reduce modulo $3$ and every field coefficient has an integer representative.

## Results and verification status

| Result | Evidence |
| --- | --- |
| Every semi-magic square satisfies $\beta(A)\le\lceil 3n/2\rceil$. | Lean theorem `Myerson.semi_magic_mod_three` in [the original proof](MyersonSemiMagicModThree.lean). |
| If $s=0$, then $\beta(A)\le 2\lfloor(2n+2)/3\rfloor$. If $s\ne0$, then $\beta(A)\le 2\lfloor(2n+1)/3\rfloor+1$. | Lean theorems `zero_line_sum_upper` and `nonzero_line_sum_upper` in [the supplement](MyersonSharpBounds.lean). |
| The worst-case support $W(n)$ satisfies $4\lfloor n/3\rfloor\le W(n)\le \lfloor4n/3\rfloor+2$ for $n\ge6$. Thus $W(n)/n\to4/3$. | The explicit inequalities are verified by `worstCase_bounds`. The limit is their direct mathematical consequence. |
| At order $n=3k$, $k\ge2$, the worst-case support among zero-line-sum squares is exactly $4k$. | Lean theorem `zero_line_sum_exact_multiple` exhibits the matching upper and lower bounds. |
| At order four, the exact maxima for common line sums $0,1,2$ are $6,5,5$, respectively. | Exhaustive Python computation with a second independently implemented enumeration of short supports. These three exact finite maxima are computational results outside Lean. |

The order-four computation also shows that Myerson’s original bound is attained, even though its asymptotic leading constant can be improved from $3/2$ to $4/3$.

The supplement’s declarations are in the `Myerson.SharpBounds` namespace. It defines $W(n)$ as the least bound valid for every semi-magic square of order $n$, which is the maximum of the individual minima because the space of squares is finite. The lower bound comes from a zero-line-sum square whose active block has one row of $1$s and another of $-1$s. The general exact values of $W(n)$ outside the cases above are left undetermined.

The [human-readable proof](PROOF.md) gives the full argument, including the exceptional order-four matching. The [contribution and AI disclosure](CONTRIBUTIONS.md) records the known provenance and its limits. This repository makes no claim of academic priority.

## Reproduce the Lean checks

Use Lean **4.36.0**, Lake from that toolchain, Git, Bash and Python **3.9 or later**. With Elan installed, `lean-toolchain` selects Lean automatically. The Lake configuration and lockfile pin Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and pin all its transitive package revisions.

From the repository root:

```sh
lake env lean --version
lake exe cache get Mathlib.Combinatorics.Hall.Basic Mathlib.Data.ZMod.Basic \
  Mathlib.LinearAlgebra.Matrix.Permutation Mathlib.Tactic
bash scripts/verify.sh
```

On a fresh checkout, Lake needs access to the public dependency repositories. The second command uses Mathlib’s official precompiled cache. If the cache launcher cannot find Lean, build it with `lake build cache` and run `lake env .lake/packages/mathlib/.lake/build/bin/cache get` with the same four module names. An existing offline installation can instead supply the exact package revisions and matching build cache under `.lake/packages/`. Keep the checked-in manifest when reproducing results.

The verification script checks the original source hash, builds both modules, audits axioms, replays both modules, and rechecks a fresh export of the main results and their transitive dependencies. It also runs the exact order-four computation and its independent cross-check. It writes temporary reports under `verification-local/`. To also run the independent kernels Nanoda and Con-Ron, use the official toolchain build containing those binaries and run:

```sh
bash scripts/verify.sh --external
```

For a full fresh replay of the original module and all its imported declarations, run `lake env leanchecker --fresh MyersonSemiMagicModThree` after building. This can take several minutes. The [original referee transcript](verification/original-referee.txt) and the [repository verification report](verification/REPRODUCTION.md) record the runs behind this release.

## Reproduce the order-four census

```sh
python3 scripts/order_four.py > order-four-local.json
cmp verification/order-four.json order-four-local.json
python3 scripts/order_four_crosscheck.py
```

The census computes shortest distances on the $3^{10}=59{,}049$ semi-magic squares. It records the full histogram and one maximizing witness in each line-sum class. The cross-check enumerates all distinct signed supports of size at most five in a separate ternary-tuple representation. The analytic six-term upper bound classifies any states it misses.

## References

1. Gerry Myerson, third semi-magic-square question in [“Open problems which might benefit from computational experiments,” MathOverflow](https://mathoverflow.net/a/499014).
2. Peter M. Gibson, [“Generalized doubly stochastic and permutation matrices over a ring,”](https://doi.org/10.1016/0024-3795(80)90185-8) *Linear Algebra and its Applications* **30** (1980), 101–107.
3. David B. Leep and Gerry Myerson, [“Marriage, Magic, and Solitaire,”](https://doi.org/10.2307/2589146) *American Mathematical Monthly* **106** (1999), 419–429.
4. Michael Bacharach, [“Matrix Rounding Problems,”](https://doi.org/10.1287/mnsc.12.9.732) *Management Science* **12** (1966), 732–742.
5. Lawrence H. Cox and John A. George, [“Controlled rounding for tables with subtotals,”](https://doi.org/10.1007/BF02216926) *Annals of Operations Research* **20** (1989), 141–157.
