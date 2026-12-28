# Arithmetic projections with many rational slopes

Take a finite set of pairs of rational numbers on which each of x, y, x + y and x + r₁y, …, x + r_k y takes at most N values. Let s = P(r₁, …, r_k)/Q(r₁, …, r_k) for integer polynomials P, Q of degree at most D with coefficients of size at most 2^D. Then x + sy takes at most N^(2 − δ) values for some δ > 0. Let δ(k, D) be the best δ that works for all choices of the r_i and of s, where D is the least possible for s.

> **Theorem 1.** There is an absolute constant C with **|k·D·δ(k, D) − 1| ≤ C·√(log(2k)/k)** for all k, D ≥ 1. So k·D·δ(k, D) → 1 as k → ∞, uniformly in D.
>
> **Theorem 2.** For all k, D ≥ 1, **1/(24(k+1)D + 5) ≤ δ(k, D) ≤ 1/((k+1)D + 2)**.

The lower bounds hold for each single configuration, with no restriction on the size of the set, on the heights of the slopes, or on how D grows with k.

Who proved what before:

- Terence Tao ([arXiv:2511.15135](https://arxiv.org/abs/2511.15135)) introduced the problem and proved the first bounds.
- Sam Vaseghi ([Zenodo](https://doi.org/10.5281/zenodo.25327186)), Astra ([Zenodo](https://doi.org/10.5281/zenodo.25683472)) and Eric Li ([arXiv:2612.38451](https://arxiv.org/abs/2612.38451)) proved that the gap has order 1/D for each fixed k.
- The order 1/(kD) is due to Astra, who proved 1/(360(k+1)D + 5) ≤ δ(k, D) ≤ 2/(kD + 1). New here is that the constant is one. Theorem 2 improves Astra's constants, and its lower bound refines Astra's proof.

The paper: [PDF](paper/main.pdf), [source](paper/main.tex), [Hexagon 2612.10381](https://hexagonmath.org/2612.10381), [interactive page](https://onlytheorems.com/paper/many-rational-projections).

## Lean

`lean/` contains a Lean 4 proof of Theorems 1 and 2. [Statements.lean](lean/Statements.lean) restates them with elementary definitions. In the namespace `RationalProjections`:

- `sharp_rate`: Theorem 1,
- `sharp_pointwise`: its lower bound for each configuration,
- `explicit_bounds`, `explicit_pointwise`: Theorem 2,
- `sd_attained`, `sd_entropy`: the least exponent exists, and is the same for cardinalities and for Shannon entropies.

Lean does not check the text of the paper line by line. The formal proof of the lower bound in Theorem 1 takes a different route in two places, which Section 8 of the paper describes. Not covered by Lean: the extension of the sharp lower bound to other fields (Theorem 11), and the general height bound (first part of Proposition 4).

The files were built from scratch on 28 December 2026 with Lean 4.33.1 and Mathlib v4.33.1. All 164 compiled modules were then replayed in Lean's kernel with `leanchecker`, without errors. To build it yourself:

```sh
cd lean
lake exe cache get
lake build
```

`Audit.lean` prints the axioms behind the theorems. They are `propext`, `Classical.choice` and `Quot.sound`, the standard three, as recorded in [audit-output.txt](lean/audit-output.txt).

The files in `lean/vendor/li` are by Eric Li ([source](https://github.com/ericlisg/sum-difference-exponents-lean)) and unchanged. The files in `lean/vendor/astra` are by Astra ([source](https://github.com/XYZOTZ/sum-difference-rational-complexity)). Eighteen of them were changed, and nine files in `lean/Projections` (names starting with `Joint`) are adapted from Astra's. Each of these says so in its first lines. Both sets are under the Apache License 2.0, included in the folders. Only the files needed for the theorems above are included.

## Tests

The programs in `check/` test the text of the paper on small cases. They need only Python 3 and take about 20 seconds together.

- `rows.py`: the examples of Section 2, in exact arithmetic
- `roots.py`: the commuting matrices of Lemma 8, in exact arithmetic
- `counts.py`: the word counts of Lemma 15 for k, D ≤ 40, in exact arithmetic
- `entropy.py`: the entropy inequalities on random small distributions, in double precision

`sh check/all.sh` runs them and compares the result with `check/output.txt`.

## Who did what

AI systems run by Mack Grenfell found and wrote the mathematics. GPT-6.3 Astra, in Codex, found the theorems and the main ideas of the proofs and wrote the Lean files, apart from those of Li and Astra. (The Astra cited above is a separate project.) Claude Opus 5.6 re-derived the arguments, simplified two steps of the sharp lower bound, and wrote the paper, `Statements.lean` and the tests.

No person has checked the proofs, and the paper has not been peer reviewed. If you find a mistake, please open an issue.

Code is under the MIT licence, except for the third-party files above. The paper is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
