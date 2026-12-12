# ShtukaHeight — honest status

Bar: a result is listed as **PROVED** only if it is a real Lean `theorem` with
**no `sorry`, no `axiom`, not vacuously true**, and `#print axioms` shows exactly
`[propext, Classical.choice, Quot.sound]`. Open conjectures are recorded as
`def : Prop` (they assert nothing and can be mistaken for nothing).

**Goal (unchanged):** a genuine, gap-free proof of integer abc — no assumptions,
no skips. The full conjecture is OPEN and is *not* claimed here. What is proved
is either (a) unconditional sub-family results, or (b) conditional reductions
with every hypothesis explicit. Nothing conditional is dressed up as abc.

Full library builds clean (`lake build` — 8723 jobs). Audit: `ShtukaHeight/Audit/Axioms.lean`.

## Proved theorems (gap-free, standard three axioms, non-vacuous)

### Core / Engine / Negative (support)
| Theorem | Module | What it says |
|---|---|---|
| `height_guided_bound` (+`_sat`) | `Core/ConditionalBound` | Silverman rearrangement `m² ≤ ((1+ε)N+C)/ĥ(P)` |
| `finite_quadratic_height_vanishes`, `no_nontrivial_witness` | `Negative/NoFiniteFieldHeight` | a quadratic height on a finite group is 0 (kills naive canonical-height-over-𝔽ₚ route) |
| `QuadraticHeight.map_zero/map_neg/vanishes_of_finite` | `Core/QuadraticHeight` | quadratic-height basics; `map_neg` needs `map_zsmul` |
| `delta_eq`, `log_c_decomp`, `abc_iff_delta` (+`_sat`) | `Core/Delta` | `δ = log c − log rad`; `abc ⟺ δ ≤ ε·log rad + C` (log-transform, not progress) |
| `slope_le_max`, `min_le_slope`, `slope_mem_Icc` (+sats) | `Engine/Slope` | elementary mediant/slope inequality |
| `mediant_lower/upper/mem_Icc`, `slope_mem_Icc_subComplement`, `subSlope_le_iff_le_complementSlope`, `subComplement_sat` | `Engine/HNPolygon` | mediant + HN-duality on finite weighted configs |
| `Semistable` + `subSlope_carrier`, `semistable_of_constant_slope`, `semistable_iff_quotient`, `exSemistable_semistable`, `exConfig_not_semistable` | `Engine/Semistable` | semistability layer; satisfiable and refutable |
| `rad_dvd`, `rad_pos`, `rad_ne_zero`, `rad_le_self`, `rad_mul_coprime` | `Conjecture/Radical` | basic facts about `rad n = ∏ primeFactors` |

### Unconditional abc content (no hypothesis)
| Theorem | Module | What it says |
|---|---|---|
| `polynomial_abc_maxDeg`, `polynomial_abc_degree_c` (+`_sat`) | `Shadows/PolynomialAbc` | **shadow 1 — function-field abc** (deg c < deg rad(abc)); core is Mathlib's Mason–Stothers |
| `rad_dvd_rad_of_dvd`, `rad_c_dvd_rad_abc` | `Shadows/AbcSquarefree` | radical monotone; `rad c ∣ rad(abc)` |
| `abc_defect` | `Shadows/AbcSquarefree` | **all triples**: `c ≤ (c / rad c)·rad(abc)` — defect = powerful part of `c` |
| `abc_squarefree` (+`_sat`) | `Shadows/AbcSquarefree` | **c squarefree ⟹ c ≤ rad(abc)** (sharp, K=1) |
| `abc_boundedPowerful` (+`_sat`) | `Shadows/AbcSquarefree` | **node ①**: `c / rad c ≤ K ⟹ c ≤ K·rad(abc)` — K-uniform, extends squarefree (K=1) |

### Conditional reduction (H) ⟹ abc — pipeline, (H) un-discharged
| Theorem | Module | What it says |
|---|---|---|
| `exp_log_bridge` | `Reductions/AbcFromH` | log-linear bound ⟹ `x ≤ e^C·r^(1+ε)` |
| `abc_of_heightHypothesis` | `Reductions/AbcFromH` | **N1**: `AbcEncoding` + (H) ⟹ abc |
| `heightHypothesis_trivial_false` | `Reductions/AbcFromH` | trivial encoding makes (H) false — (H) carries all weight |
| `logc_le_of_productFormula` | `Reductions/ProductFormula` | abstract Vojta chain: `harch`, `pos=neg`, `hfin` ⟹ `log c ≤ (1+ε)log rad + C` |
| `AdelicData.pos_eq_neg` | `Reductions/ProductFormulaObject` | the bridge `pos = neg` **derived** from the product formula `∑ val = 0` (no longer assumed) |
| `logc_le_of_adelic`, `exAdelic_nonvacuous` | `Reductions/ProductFormulaObject` | height bound from one global section; non-vacuous witness `pos=neg=1≠0` |
| `abc_of_productFormulaRoute` | `Reductions/HeightPipeline` | `ProductFormulaRoute` ⟹ abc |
| `productFormulaRoute_of_heightHypothesis` | `Reductions/HeightPipeline` | encoding + (H) ⟹ `ProductFormulaRoute` |
| `abc_of_heightHypothesis_viaPF` | `Reductions/HeightPipeline` | **capstone**: (H) ⟹ abc, routed through `AdelicData` |

### Conditional shadows of abc — consequences that ASSUME abc
| Theorem | Module | What it says |
|---|---|---|
| `abc_pow_bound` | `Shadows/AbcConsequences` | shared core: abc ⟹ `c ≤ C·rad^(n+1)` |
| `abc_radical_sq` / `abc_radical_cube` | `Shadows/AbcConsequences` | C1/C2: abc ⟹ `c ≤ C·rad²` / `c ≤ C·rad³` |
| `abc_triple_product` | `Shadows/AbcConsequences` | C3: abc ⟹ `a·b·c ≤ C·rad⁶` |

## Stated only — NOT proven (recorded as `def : Prop`, assert nothing)

| Object | Module | Status |
|---|---|---|
| `AbcConjecture` | `Conjecture/Statements` | OPEN |
| `HeightHypothesis` (the shtuka hypothesis H) | `Conjecture/Statements` | OPEN — abc-strength |
| `ProductFormulaRoute` | `Reductions/HeightPipeline` | OPEN — *weaker* than (H) (only the triples are constrained), yet still ⟹ abc |
| ERH, Mordell, BSD, Bombieri–Lang, Hall, Pillai | — | would-be shadows of (H); conditional, deliberately not stubbed |

## Honest caveats
- **Full abc is OPEN and not proved here.** The unconditional lane reaches only
  sub-families: `abc_boundedPowerful` is K-uniform, and the powerful part
  `c/rad c` is *unbounded* over all triples, so this is a genuine slice, not abc.
- The three `AbcConsequences` shadows are **conditional on abc** (hence on (H)) —
  they assume abc and do not advance it.
- The (H) ⟹ abc pipeline is a **reduction**: (H) / `ProductFormulaRoute` ride as
  explicit un-discharged inputs. Proving (H) is at least as hard as proving abc.
- `abc_iff_delta` is a definitional log-transform, not progress on abc.
- `Engine/*` is the elementary mediant/duality layer, not the full HN filtration.

## What is deliberately absent
No classical result requiring objects missing from Mathlib (absolute shtukas,
Arakelov RR on Spec ℤ, Bost's archimedean bound, Vojta's inequality) is stubbed.
Omitted, not faked. `STATUS.md` is kept in sync with every change.
