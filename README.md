# Erdős 954 (Rosen's sequence): partial results in Lean

Nothing here settles the problem. Notation: `A` is the set of terms, `R(x) = solutionCount x`, `E(x) = R(x) - x ≥ 0`.

| File | Theorem | Statement |
|---|---|---|
| `Upper` | `upper` (restated as `limsup_bound` in `Check`) | eventually `R(x) ≤ 1.95 x` |
| `GapRefute` | `not_erdos_954_of_gaps` (restated as `gap_criterion` in `Check2`) | if for some `δ > 0` infinitely many gaps satisfy `a_{k+1} - a_k ≥ a_k^(5/8+δ)`, then `E = O(x^(1/4+ε))` for all `ε` is false |
| `Refute` | `not_erdos_954_of_pairs` (restated as `criterion` in `Check`) | the same conclusion if infinitely often there are `≥ X^(1/2+δ)` pairs of terms `≤ X` at distance `≤ √X` |
| `Gaps` | `not_upper_iff` | `R(x) ≤ (1+o(1)) x` fails iff for some `δ > 0` infinitely often `a_{k+1} ≥ (1+δ) a_k` |
| `Cluster` | `cluster_bound`, `T1_le` | the number of close pairs is bounded by a smoothed L² norm of `E` |
| `SumFree` | `main` | an explicit sum-free set with `|R(x) - x| ≤ C x^(1/3) log(x+2)` |

No `sorry`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## Build

The statements use the definitions of [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) at commit `9097e2f90e66` (Lean 4.33.1).
Copy `Rosen954/` and `OMAReductions/` into a checkout of that commit, append this to its `lakefile.toml`, and run `lake build Rosen954`.

```toml
[[lean_lib]]
name = "OMAReductions"
globs = ["OMAReductions.+"]

[[lean_lib]]
name = "Rosen954"
globs = ["Rosen954.+"]
```

## Numerics

`numerics/table.cpp` prints term counts and the maximum of `E` up to 10^8. `numerics/gaps.py` lists the largest gap per octave from the
audited terms to 10^14 in [cubres/erdos-954-computations](https://github.com/cubres/erdos-954-computations).

## Credit

`OMAReductions/R_Erdos954_erdos_954_variants_upper_R1.lean` is by LordMike (Apache-2.0, from lefttosolve2/open-math-agents), unchanged. `Base` and `Gaps` use its basic lemmas.
1337isnot1337/solved-conjectures #1152 has the equivalence in `Gaps` on paper, and an earlier window inequality giving `R(x) ≤ 9x + O(√x)`. The rest of the Lean was written by Claude.
License: Apache-2.0.
