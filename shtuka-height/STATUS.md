# ShtukaHeight — honest status

Bar: a result is listed as **PROVED** only if it is a real Lean `theorem` with
**no `sorry`, no `axiom`, not vacuously true**, and `#print axioms` shows exactly
`[propext, Classical.choice, Quot.sound]`. Open conjectures are recorded as
`def : Prop` (they assert nothing and can be mistaken for nothing).

**Goal (unchanged):** a genuine, gap-free proof of integer abc — no assumptions,
no skips. The full conjecture is OPEN and is *not* claimed here. What is proved
is either (a) unconditional sub-family results, or (b) conditional reductions
with every hypothesis explicit. Nothing conditional is dressed up as abc.

Full library builds clean (`lake build` — 8735 jobs). Audit: `ShtukaHeight/Audit/Axioms.lean`.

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
| `abc_twoSided` | `Shadows/TwoSided` | **node ⑤**: `c ≤ 2·P(a)·P(b)·rad(abc)` (from `c ≤ 2ab`) — the powerful parts of `a` and `b` also pay for `c` |
| `abc_twoSquarefree` (+`_sat`) | `Shadows/TwoSided` | **a, b both squarefree ⟹ `c ≤ 2·rad(abc)`** (new unconditional family; `c` may be non-squarefree, e.g. `1+3=4`) |
| `abc_boundedTwoSided`, `abc_minPowerful` | `Shadows/TwoSided` | `P(a)P(b) ≤ K ⟹ c ≤ 2K·rad(abc)`; combined `c ≤ min(P(c), 2P(a)P(b))·rad(abc)` |
| `abc_ladder`, `abc_cubeExcess` | `Shadows/CubeFree` | **cube-free ladder, every rung k**: `c(c−1) ≤ rad(abc)^k · E_k(abc)`, `E_k` = prime excess above exponent `k`; k=2 is the cube-full excess. No coprimality needed |
| `abc_cubeFree` (+`_sat_1_3_4`, `_sat_4_5_9`) | `Shadows/CubeFree` | **abc cube-free ⟹ `c ≤ rad(abc)`** — covers `4+5=9` (abc=180), which neither squarefree result reaches; sharp on `1+8=9` (`72 = 6²·2`) |
| `abc_powFree_rung` | `Shadows/CubeFree` | abc `(k+1)`-free ⟹ `(c−1)² ≤ rad(abc)^k` |

### Exact reformulations of abc (ideas 1 + 10) — isolate the open content, do not reduce it
| Theorem | Module | What it says |
|---|---|---|
| `rad_abc_split` | `Shadows/PowerfulSplit` | coprime `a+b=c` ⟹ `rad(abc) = rad a · rad b · rad c` |
| `abc_triple_iff_split` | `Shadows/PowerfulSplit` | per triple, same `C`: `c ≤ C·rad(abc)^(1+ε)` ⟺ `P(c) ≤ C·rad a·rad b·rad(abc)^ε` |
| `abc_iff_powerfulSplit` | `Shadows/PowerfulSplit` | **abc ⟺ `PowerfulSplitBound`** (corrected powerful-part obstruction) |
| `powerful_eq_prod`, `log_powerful_eq_excess` | `Shadows/PowerfulSplit` | `P(c) = ∏ p^(v_p(c)−1)`, so `log P(c) = Σ (v_p(c)−1)·log p` |
| `abc_iff_localExcess` | `Shadows/PowerfulSplit` | **abc ⟺ `LocalExcessBound`**: `excess c ≤ log rad a + log rad b + ε·log rad(abc) + C` |
| `powerfulSplit_sat`, `excess_nine` | `Shadows/PowerfulSplit` | non-vacuity on `1+8=9`: `P(9)=3`, `excess 9 = log 3` |

### Counting form (idea 2) and witness bank (idea 9)
| Theorem | Module | What it says |
|---|---|---|
| `abc_iff_finiteExceptions` | `Shadows/AbcCounting` | **abc ⟺ `FiniteExceptions`**: for each ε > 0 only finitely many triples have `rad(abc)^(1+ε) < c` |
| `exceptions_nonempty` | `Shadows/AbcCounting` | non-vacuity: `1+8=9` is an exception at level ε = 1/5 |
| `quality_1_8_9`, `quality_3_125_128` | `Shadows/QualityBank` | quality `q = log c / log rad(abc)` exceeds 6/5 and 7/5 respectively |
| `quality_reyssat` | `Shadows/QualityBank` | Reyssat's `2 + 3^10·109 = 23^5`: `rad(abc) = 15042`, `q > 8/5` |
| `exists_quality_gt_one` | `Shadows/QualityBank` | quality above 1 occurs |

### Frey–Szpiro sandwich — abc ⟹ FreySzpiro ⟹ abc with exponent 3/2
| Theorem | Module | What it says |
|---|---|---|
| `freyCurve_Δ` (+`_witness`) | `Shadows/FreySzpiro` | the Frey curve `y² = x(x−a)(x+b)` as a Mathlib `WeierstrassCurve ℤ` has `Δ = 16a²b²(a+b)²`; `Δ = 82944` for `1+8=9` |
| `abc_implies_freySzpiro` | `Shadows/FreySzpiro` | abc ⟹ `16(abc)² ≤ C·rad(abc)^(6+ε)` |
| `freySzpiro_implies_weakAbc` | `Shadows/FreySzpiro` | that Szpiro-type bound ⟹ abc with exponent 3/2 (`c ≤ C·rad(abc)^(3/2+ε)`) |
| `abc_implies_weakAbc_three_halves` | `Shadows/FreySzpiro` | the sandwich composed |

### Boundary results (ideas 3 + 6 + 8) — where constant bounds provably die
| Theorem | Module | What it says |
|---|---|---|
| `three_pow_two_pow`, `boundary_family` | `Shadows/AbcBoundary` | `3^(2^(n+1)) = 2^(n+3)·m + 1`; family `1 + b = c` with `rad(abc) ≤ 6m < c / 2^n` |
| `no_constant_abc` | `Shadows/AbcBoundary` | **abc with ε = 0 is FALSE** (integer Mason–Stothers analogue fails) |
| `powerful_unbounded` | `Shadows/AbcBoundary` | `c / rad c` is unbounded over coprime triples |
| `naive_powerful_bound_false` | `Shadows/AbcBoundary` | the naive `P(c) ≤ K·rad(abc)^(1/2)` is FALSE — the factor `rad a·rad b` is necessary |

### abc for almost all triples (unconditional, elementary)
| Theorem | Module | What it says |
|---|---|---|
| `powerful_le_sq` | `Shadows/AbcAlmostAll` | every `n > 0` has a square divisor `m²` with `P(n) ≤ m²` (via `n = m²·s`, `s` squarefree) |
| `exception_powerful` | `Shadows/AbcAlmostAll` | `c > T·rad(abc)` ⟹ `P(c) > T` |
| `card_badC_le` | `Shadows/AbcAlmostAll` | `#{c ≤ N : P(c) > T} ≤ 2N / (⌊√T⌋ + 1)` (multiples of `m²` + telescoping `Σ 1/m²`) |
| `card_exceptions_le` | `Shadows/AbcAlmostAll` | **`#{coprime (a,b): a+b ≤ N, c > T·rad(abc)} ≤ 2N² / (⌊√T⌋ + 1)`** — with `T = N^δ` the exceptions are a vanishing fraction of all pairs |
| `exceptionPairs_nonempty` | `Shadows/AbcAlmostAll` | non-vacuity: `1+8=9` is an exception at `T = 1` |
| `card_exceptionsFn_le` | `Shadows/AbcAlmostAllMono` | per-triple threshold: for monotone `f` and any `L`, `#{coprime (a,b): a+b ≤ N, c > f(c)·rad(abc)} ≤ L² + 2N² / (⌊√f(L)⌋ + 1)` |

### Conditional reduction (H) ⟹ abc — pipeline, (H) un-discharged
| Theorem | Module | What it says |
|---|---|---|
| `exp_log_bridge` | `Reductions/AbcFromH` | log-linear bound ⟹ `x ≤ e^C·r^(1+ε)` |
| `abc_of_heightHypothesis` | `Reductions/AbcFromH` | **N1**: `AbcEncoding` + (H) ⟹ abc |
| `heightHypothesis_trivial_false` | `Reductions/AbcFromH` | trivial encoding makes (H) false — (H) carries all weight |
| `logc_le_of_productFormula` | `Reductions/ProductFormula` | abstract Vojta chain: `harch`, `pos=neg`, `hfin` ⟹ `log c ≤ (1+ε)log rad + C` |
| `AdelicData.pos_eq_neg` | `Reductions/ProductFormulaObject` | the bridge `pos = neg` **derived** from the product formula `∑ val = 0` (no longer assumed) |
| `logc_le_of_adelic`, `exAdelic_nonvacuous` | `Reductions/ProductFormulaObject` | height bound from one global section; non-vacuous witness `pos=neg=1≠0` |
| `log_eq_sum_factorization` | `Reductions/IntegerAdelic` | unique factorization, logged: `log n = Σ v_p(n)·log p` |
| `integerAdelic`, `integerAdelic_pos/neg` | `Reductions/IntegerAdelic` | **idea 5**: the genuine integer section of `n` (places ∞ and `p ∣ n`) as `AdelicData`; product formula PROVED; `pos = neg = log n` |
| `integerAdelic_nonvacuous` | `Reductions/IntegerAdelic` | witness `n = 12`: `pos = neg = log 12 ≠ 0` |
| `abc_iff_integerAdelic` | `Reductions/IntegerAdelic` | **abc ⟺ non-archimedean bound for the genuine section at `c`** — archimedean input now holds with equality |
| `weilEncoding` | `Reductions/WeilEncoding` | **idea 4**: genuine geometric `AbcEncoding` on `ℙ¹(ℚ)`: Weil height `log max(|u|,v)`, floor = truncated counting function of `0 + 1 + ∞` |
| `point_cases` | `Reductions/WeilEncoding` | every point is `0`, `1`, or comes from a positive coprime triple (three sign cases) |
| `weil_heightHypothesis_iff_abc` | `Reductions/WeilEncoding` | **(H) on the Weil encoding ⟺ abc** (truncated Vojta for `ℙ¹ ∖ {0,1,∞}` over `ℚ`) — contrast `heightHypothesis_trivial_false` |
| `abc_of_productFormulaRoute` | `Reductions/HeightPipeline` | `ProductFormulaRoute` ⟹ abc |
| `productFormulaRoute_of_heightHypothesis` | `Reductions/HeightPipeline` | encoding + (H) ⟹ `ProductFormulaRoute` |
| `abc_of_heightHypothesis_viaPF` | `Reductions/HeightPipeline` | **capstone**: (H) ⟹ abc, routed through `AdelicData` |

### Integer Wronskian (option 4) — where Mason–Stothers breaks over ℤ
| Theorem | Module | What it says |
|---|---|---|
| `arithDeriv_mul`, `arithDeriv_prime_pow` | `Shadows/IntegerWronskian` | arithmetic derivative `D` (defined here; Mathlib has none): full Leibniz rule, `D(p^k) = k·p^(k−1)` |
| `powerful_mul_dvd_intWronskian` | `Shadows/IntegerWronskian` | **`P(a)·P(b) ∣ W(a,b) = a·D b − D a·b`** — the "repeated factors divide W" half ports exactly, no hypotheses |
| `intWronskian_eq_iff`, `arithDeriv_not_additive` | `Shadows/IntegerWronskian` | **breakdown point**: `W(a,c) = W(a,b)` ⟺ `D c = D a + D b`, and `D` is not additive (`1+8=9`: `0+12 ≠ 6`) |
| `additive_triple_abc_log` (+`_sat`) | `Shadows/IntegerWronskian` | on *additive* triples with `W ≠ 0`: `2c ≤ log₂(c)·rad(abc)`; witness `11+14=25`. Additivity is a coincidence, so this does not advance abc |
| `intWronskian_four_27` | `Shadows/IntegerWronskian` | `W(4,27) = 0`: the `W ≠ 0` hypothesis is genuine |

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
| `PowerfulSplitBound`, `LocalExcessBound` | `Shadows/PowerfulSplit` | OPEN — each proved *equivalent* to abc |
| `FiniteExceptions` | `Shadows/AbcCounting` | OPEN — proved *equivalent* to abc |
| `TwoSidedBound` | `Shadows/TwoSided` | OPEN — a *sufficient* strengthening of abc (`abc_of_twoSidedBound`); not proved equivalent |
| `FreySzpiro`, `WeakAbc θ` | `Shadows/FreySzpiro` | OPEN — `FreySzpiro` uses `rad(abc)` in place of the conductor (they agree up to a power of 2; that fact is NOT formalized) |
| `ProductFormulaRoute` | `Reductions/HeightPipeline` | OPEN — proved *equivalent* to abc (`productFormulaRoute_iff_abc`, via the Weil encoding) |
| ERH, Mordell, BSD, Bombieri–Lang, Hall, Pillai | — | would-be shadows of (H); conditional, deliberately not stubbed |

## Honest caveats
- **Full abc is OPEN and not proved here.** The unconditional lane reaches only
  sub-families: `abc_boundedPowerful` is K-uniform, and the powerful part
  `c/rad c` is *unbounded* over all triples, so this is a genuine slice, not abc.
- The three `AbcConsequences` shadows are **conditional on abc** (hence on (H)) —
  they assume abc and do not advance it.
- `abc_iff_integerAdelic` removes every modeling assumption from the Vojta
  chain: the product formula is proved and the archimedean side is exact.
  What is left is precisely the non-archimedean bound, i.e. abc itself.
- `weil_heightHypothesis_iff_abc` shows (H) on a faithful geometric encoding is
  exactly as strong as abc: the hypothesis is the right one, and it is open.
- The (H) ⟹ abc pipeline is a **reduction**: (H) / `ProductFormulaRoute` ride as
  explicit un-discharged inputs. Proving (H) is at least as hard as proving abc.
- `abc_iff_delta`, `abc_iff_powerfulSplit`, `abc_iff_localExcess` and
  `abc_iff_finiteExceptions` are exact
  reformulations: they isolate where abc is hard, they do not make it easier.
- `card_exceptions_le` is an *almost-all* statement with threshold `N^δ`, not
  `rad(abc)^ε`; the exceptional set is small but not empty, so this is not abc.
- `naive_powerful_bound_false` corrects an earlier informal claim that
  `P(c) ≤ K·rad(abc)^ε` was equivalent to abc: it is false.
- `Engine/*` is the elementary mediant/duality layer, not the full HN filtration.

## What is deliberately absent
No classical result requiring objects missing from Mathlib (absolute shtukas,
Arakelov RR on Spec ℤ, Bost's archimedean bound, Vojta's inequality) is stubbed.
Omitted, not faked. `STATUS.md` is kept in sync with every change.
