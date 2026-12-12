# ShtukaHeight — honest status

Bar: a result is listed as **PROVED** only if it is a real Lean `theorem` with
**no `sorry`, no `axiom`, not vacuously true**, and `#print axioms` shows exactly
`[propext, Classical.choice, Quot.sound]`. Open conjectures are recorded as
`def : Prop` (they assert nothing and can be mistaken for nothing).

Full library builds clean (`lake build` — 2017 jobs). Audit: `ShtukaHeight/Audit/Axioms.lean`.

## Proved theorems (gap-free, standard three axioms, non-vacuous)

| Theorem | Module | What it says |
|---|---|---|
| `height_guided_bound` | `Core/ConditionalBound` | Silverman rearrangement: `ĥ(Q)=m²ĥ(P)`, `ĥ(Q)≤(1+ε)N+C`, `0<ĥ(P)` ⟹ `m² ≤ ((1+ε)N+C)/ĥ(P)` |
| `height_guided_bound_sat` | `Core/ConditionalBound` | non-vacuity witness |
| `finite_quadratic_height_vanishes` | `Negative/NoFiniteFieldHeight` | a quadratic height on a finite group is identically 0 |
| `no_nontrivial_witness` | `Negative/NoFiniteFieldHeight` | the obstruction instantiated (kills naive canonical-height-over-𝔽ₚ / ECDLP route) |
| `QuadraticHeight.map_zero` | `Core/QuadraticHeight` | `h 0 = 0` |
| `QuadraticHeight.map_neg` | `Core/QuadraticHeight` | `h (-g) = h g` (needs `map_zsmul`; **not** derivable from the ℕ-law alone) |
| `QuadraticHeight.vanishes_of_finite` | `Core/QuadraticHeight` | finite ⟹ identically 0 |
| `delta_eq`, `log_c_decomp` | `Core/Delta` | `δ(c,rad) = log c − log rad`; decomposition of `log c` |
| `abc_iff_delta` | `Core/Delta` | `c ≤ exp(C)·rad^(1+ε) ⟺ δ ≤ ε·log rad + C` — a **log-transform identity**, not a proof of abc |
| `abc_iff_delta_sat` | `Core/Delta` | non-vacuity witness |
| `slope_le_max`, `min_le_slope` | `Engine/Slope` | mediant/slope inequality: weighted slope lies between per-piece bounds (elementary core of HN slope) |
| `slope_le_max_sat`, `min_le_slope_sat`, `slope_mem_Icc` | `Engine/Slope` | witnesses + `slope ∈ Icc(min,max)` |
| `rad_dvd`, `rad_pos`, `rad_ne_zero`, `rad_le_self`, `rad_mul_coprime` | `Conjecture/Radical` | basic facts about `rad n = ∏ primeFactors` |
| `mediant_lower`, `mediant_upper`, `mediant_mem_Icc` | `Engine/HNPolygon` | two-term mediant: `(a+b)/(p+q)` lies between `a/p` and `b/q` |
| `WeightedConfig` + `totalRank_pos`, `subRank_pos` | `Engine/HNPolygon` | finite weighted config (rank>0, degree); positivity of ranks |
| `slope_mem_Icc_subComplement` | `Engine/HNPolygon` | total slope is the mediant of a sub-family's slope and its complement's (core HN mediant identity) |
| `subSlope_le_iff_le_complementSlope` | `Engine/HNPolygon` | a sub is non-destabilizing ⟺ its complementary quotient is (HN duality) |
| `subComplement_sat` | `Engine/HNPolygon` | non-vacuity witness (`Fin 2`, sub `{0}`, complement `{1}`) |
| `Semistable` (def) + `subSlope_carrier` | `Engine/Semistable` | semistable = no sub-family beats the total slope |
| `semistable_of_constant_slope` | `Engine/Semistable` | if degree = μ·rank on every piece, the config is semistable |
| `semistable_iff_quotient` | `Engine/Semistable` | semistable ⟺ every proper quotient has slope ≥ total (duality form) |
| `exSemistable_semistable`, `exConfig_not_semistable` | `Engine/Semistable` | the predicate is satisfiable AND refutable (non-trivial both ways) |
| `polynomial_abc_maxDeg` | `Shadows/PolynomialAbc` | function-field abc: each of deg a, b, c < deg rad(abc) (not all derivs zero) |
| `polynomial_abc_degree_c` | `Shadows/PolynomialAbc` | **shadow 1 (function-field abc), unconditional**: deg c < deg rad(abc) |
| `polynomial_abc_sat` | `Shadows/PolynomialAbc` | hypotheses satisfiable over ℚ[X] (a=X, b=1, c=-(X+1)) |
| `exp_log_bridge` | `Reductions/AbcFromH` | a log-linear bound exponentiates to `x ≤ e^C·r^(1+ε)` |
| `abc_of_heightHypothesis` | `Reductions/AbcFromH` | **node N1**: an `AbcEncoding` interface + hypothesis (H) ⟹ `AbcConjecture` (reduction; (H) is an un-discharged input) |
| `heightHypothesis_trivial_false` | `Reductions/AbcFromH` | on the trivial encoding (H) is false — the interface alone is vacuous, (H) carries all weight |
| `rad_dvd_rad_of_dvd`, `rad_c_dvd_rad_abc` | `Shadows/AbcSquarefree` | radical is monotone; every prime of c divides abc, so rad c ∣ rad(abc) |
| `abc_defect` | `Shadows/AbcSquarefree` | **all triples**: c ≤ (c / rad c)·rad(abc) — the abc defect is the powerful part of c |
| `abc_squarefree` | `Shadows/AbcSquarefree` | **unconditional abc on squarefree family**: c squarefree ⟹ c ≤ rad(abc) (sharp, C=1 ε=0) |
| `abc_squarefree_sat` | `Shadows/AbcSquarefree` | non-vacuity: 1+1=2, 2 ≤ rad(2) |

## Stated only — NOT proven (recorded as `def : Prop`, assert nothing)

| Object | Module | Status |
|---|---|---|
| `AbcConjecture` | `Conjecture/Statements` | OPEN |
| `HeightHypothesis` (the shtuka hypothesis H) | `Conjecture/Statements` | OPEN |
| integer abc, ERH, Mordell, BSD, Bombieri–Lang, Hall, Pillai | — | conditional on open H — deliberately omitted (a conditional theorem carries an assumption, which fails the bar) |
| **function-field abc (shadow 1)** | `Shadows/PolynomialAbc` | **PROVED unconditionally** — the one shadow whose analytic core (Mason–Stothers) is already a Mathlib theorem |

## Honest caveats surfaced during the build
- `abc_iff_delta` is a definitional log-transform, not progress on abc. It uses `1 ≤ rad` (slightly stronger than the `0 < rad` strictly needed).
- `Engine/Slope` is the *elementary* mediant inequality, not the full Harder–Narasimhan slope theorem over a category of bundles.
- `QuadraticHeight` carries an explicit `map_zsmul` field because `map_neg` is provably **not** a consequence of the ℕ-scaling law (counterexample on ℤ).
- `Engine/HNPolygon` is the *mediant/duality* layer on finite configs — it is the exact arithmetic of HN slopes, but not yet the HN **filtration** (existence/uniqueness of the canonical destabilizing sub), which needs an order/well-foundedness argument over sub-families.

## What is deliberately absent
No classical result that would require objects missing from Mathlib (absolute shtukas, Arakelov RR on Spec ℤ, Bost's archimedean bound) is stubbed. Omitted, not faked.
