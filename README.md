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

### Rescaled simulation (not proved, a guess about the weak form)

`numerics/rescaled.cpp` replaces the sequence by real masses on a grid, fills one octave by the greedy rule, and coarsens by 2. It is a model of the sequence, not the sequence.
Started from random clusters (`rescaled LG OCTAVES 1 0.003 SEED`, 8 seeds), after about 80 octaves of burn-in the largest gap per octave, divided by the grid size (the octave's end), fluctuates around a level:

| grid | octaves | largest gap / x | mean E / x |
|---|---|---|---|
| 2^16 | 640 to 1000 | 0.0020 | 1.0e-5 |
| 2^18 | 640 to 1000 | 0.0024 | 1.7e-5 |
| 2^20 | 320 to 480 | 0.0022 | 1.5e-5 |

The submission to erdosproblemaday.com says "near 0.0024". That is the 2^18 value, and 0.0020 to 0.0024 is the fairer range. If the sequence behaves like the model, gaps stay at a positive fraction of `x` and the weak form fails. Reasons to doubt it:
- The three grids differ by up to 20% in the gap and 70% in `E/x`, with no clear limit. Burn-in values are higher (0.0027 in octaves 40 to 80), so short runs mislead.
- Coarsening changes `E`, and other coarsening rules gave other levels on small grids (agreement within about 30% at 2^22).
- The exactly smooth start (mode 0) is a grid-locked fixed point and does not reach this level.
- The true sequence, audited to 10^14, has shown no flattening. Its largest relative gap is still falling slowly, at 0.0031 near 10^14.

## Credit

`OMAReductions/R_Erdos954_erdos_954_variants_upper_R1.lean` is by LordMike (Apache-2.0, from lefttosolve2/open-math-agents), unchanged. `Base` and `Gaps` use its basic lemmas.
It also has the easy direction of `not_upper_iff`, small gaps imply `R(x) ≤ (1+o(1)) x`, in the form `H1 → H2 → upper`, where `H1` (`k^2 ≤ 100 a_k`) is left as a hypothesis. New in `Gaps` is the Lean proof of the hard direction, through Karamata's Tauberian theorem.

[1337isnot1337/solved-conjectures #1152](https://github.com/1337isnot1337/solved-conjectures/issues/1152) (28 November 2026) has, on paper:
- a window inequality giving `R(x) ≤ 9x + O(√x)`, the earlier form of `upper`;
- the equivalence in `Gaps`;
- a Laplace-transform criterion against `E = O(x^θ)` with `θ < 1/2`, and a self-sum lemma, `E(2b+2H) ≥ L(L+1)/2 - 2H` for `L` terms in `[b, b+H)`. These are the nearest earlier conditions to `GapRefute` and `Refute`.

The set in `SumFree` is sum-free because its positive elements are all 1 mod 3. The work there is in the error bound.

The rest of the Lean was written by Claude. erdosproblemaday.com [checked the package](https://erdosproblemaday.com/submission/9v2bpx) at commit `dc42107` with an AI referee (verdict: partial).
License: Apache-2.0.
