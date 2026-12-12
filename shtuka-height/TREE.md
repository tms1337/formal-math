# TREE — test-driven proof tree of the ShtukaHeight library

Legend: `[x]` = green, a gap-free Lean `theorem` (no `sorry`, no `axiom`, no
`native_decide`; axioms within `propext`, `Classical.choice`, `Quot.sound`).
`[ ]` = red, an open statement carried as `def ... : Prop`, asserted nowhere.
Every red node is annotated with its relation to abc and the Lean theorem that
proves that relation.

**The abc conjecture is OPEN. Nothing in this library proves it.**

## Totals

| count | value |
|---|---|
| modules scanned (all of `ShtukaHeight/`, excluding `Audit/`) | 28 |
| proved theorems (green) | 169 |
| open nodes (red, `def : Prop` conjectures/hypotheses) | 9 |

Open-node relations to abc at a glance:

| open node | module | relation to abc | proved by |
|---|---|---|---|
| `AbcConjecture` | Conjecture/Statements | is abc | (definition) |
| `HeightHypothesis` | Conjecture/Statements | sufficient for every encoding; equivalent on the Weil encoding; false on the trivial encoding | `abc_of_heightHypothesis`, `weil_heightHypothesis_iff_abc`, `heightHypothesis_trivial_false` |
| `FiniteExceptions` | Shadows/AbcCounting | equivalent | `abc_iff_finiteExceptions` |
| `PowerfulSplitBound` | Shadows/PowerfulSplit | equivalent | `abc_iff_powerfulSplit` |
| `LocalExcessBound` | Shadows/PowerfulSplit | equivalent | `abc_iff_localExcess` |
| `ProductFormulaRoute` | Reductions/HeightPipeline | equivalent | `productFormulaRoute_iff_abc` |
| `TwoSidedBound` | Shadows/TwoSided | sufficient (stronger than abc) | `abc_of_twoSidedBound` |
| `FreySzpiro` | Shadows/FreySzpiro | implied by abc (weaker); implies `WeakAbc (3/2)` | `abc_implies_freySzpiro`, `freySzpiro_implies_weakAbc` |
| `WeakAbc θ` | Shadows/FreySzpiro | `θ = 1`: equivalent; `θ = 3/2`: implied by abc (weaker) | `abc_iff_weakAbc_one`, `abc_implies_weakAbc_three_halves` |

Note on `WeakAbc θ`: no instance of `WeakAbc θ` is proved anywhere in the library.

Predicates that are `def : Prop` but are NOT open statements (they are
properties of data, used as hypotheses): `Semistable`, `ValidTriple`, `PowFree`,
`CubeFree`.

---

## 1. Conjecture

### Conjecture/Statements (0 theorems, 2 open nodes)

- [ ] `AbcConjecture` — the abc conjecture itself. OPEN.
  - equivalent: `FiniteExceptions` (`abc_iff_finiteExceptions`)
  - equivalent: `PowerfulSplitBound` (`abc_iff_powerfulSplit`)
  - equivalent: `LocalExcessBound` (`abc_iff_localExcess`)
  - equivalent: `WeakAbc 1` (`abc_iff_weakAbc_one`)
  - equivalent: `HeightHypothesis` on `weilEncoding` (`weil_heightHypothesis_iff_abc`)
  - sufficient: `TwoSidedBound` (`abc_of_twoSidedBound`)
  - equivalent: `ProductFormulaRoute` (`productFormulaRoute_iff_abc`)
  - implied (weaker): `FreySzpiro` (`abc_implies_freySzpiro`)
  - implied (weaker): `WeakAbc (3/2)` (`abc_implies_weakAbc_three_halves`)
- [ ] `HeightHypothesis h ρ` — central height hypothesis (H), abstract shape. OPEN.
  Sufficient for abc on any `AbcEncoding` (`abc_of_heightHypothesis`,
  `abc_of_heightHypothesis_viaPF`); equivalent to abc on the Weil encoding
  (`weil_heightHypothesis_iff_abc`); provably false on the trivial encoding
  (`heightHypothesis_trivial_false`), so all content is in (H), not the interface.

---

## 2. Unconditional (abc-shaped bounds proved outright on restricted families)

### Shadows/PolynomialAbc (3 theorems)

- [x] `polynomial_abc_maxDeg` — function-field abc, max-degree form
- [x] `polynomial_abc_degree_c` — deg c below deg radical(abc)
- [x] `polynomial_abc_sat` — hypotheses satisfiable over Q[X]

### Shadows/AbcSquarefree (7 theorems)

- [x] `rad_dvd_rad_of_dvd` — radical is monotone under divisibility
- [x] `rad_c_dvd_rad_abc` — rad c divides rad(abc)
- [x] `abc_defect` — c bounded by powerful part times rad(abc)
- [x] `abc_squarefree` — squarefree c gives c ≤ rad(abc)
- [x] `abc_boundedPowerful` — bounded powerful part gives linear bound
- [x] `abc_boundedPowerful_sat` — witness 1+8=9 beyond squarefree
- [x] `abc_squarefree_sat` — witness 1+1=2

### Shadows/TwoSided (7 theorems, 1 open node)

- [x] `abc_twoSided` — c ≤ 2 P(a) P(b) rad(abc)
- [x] `powerful_of_squarefree` — squarefree means powerful part one
- [x] `abc_twoSquarefree` — a, b squarefree gives c ≤ 2 rad(abc)
- [x] `abc_boundedTwoSided` — bounded P(a)P(b) gives linear bound
- [x] `abc_minPowerful` — c ≤ min(P(c), 2P(a)P(b)) rad(abc)
- [x] `abc_twoSquarefree_sat` — witness 1+3=4
- [x] `abc_of_twoSidedBound` — TwoSidedBound implies abc
- [ ] `TwoSidedBound` — min powerful part ≤ C rad^ε. OPEN. **Sufficient** for abc
  (`abc_of_twoSidedBound`); converse not proved.

### Shadows/CubeFree (16 theorems) — NEW

- [x] `cubeExcess_eq_powerExcess_two` — cube excess is rung-2 excess
- [x] `self_le_rad_pow_mul_powerExcess` — n ≤ rad(n)^k times k-excess
- [x] `self_le_rad_sq_mul_cubeExcess` — n ≤ rad(n)^2 times cube excess
- [x] `powFree_succ_iff_powerExcess_eq_one` — (k+1)-free iff k-excess is one
- [x] `cubeFree_iff_cubeExcess_eq_one` — cube-free iff cube excess is one
- [x] `mul_pred_le_abc` — c(c-1) ≤ abc for positive triples
- [x] `abc_ladder` — c(c-1) ≤ rad(abc)^k times k-excess
- [x] `abc_cubeExcess` — c(c-1) ≤ rad(abc)^2 times cube excess
- [x] `abc_powFree_rung` — (k+1)-free abc gives c(c-1) ≤ rad^k
- [x] `abc_cubeFree` — cube-free abc gives c ≤ rad(abc)
- [x] `cubeFree_twelve` — 12 is cube-free
- [x] `cubeFree_oneEighty` — 180 is cube-free
- [x] `abc_cubeFree_sat_1_3_4` — witness 1+3=4, abc=12 cube-free
- [x] `abc_cubeFree_sat_4_5_9` — witness 4+5=9, beyond both squarefree results
- [x] `cubeExcess_seventyTwo` — cube excess of 72 is 2
- [x] `abc_cubeExcess_sharp_1_8_9` — main theorem is equality on 1+8=9

### Shadows/IntegerWronskian (27 theorems) — NEW

Integer port of the Mason–Stothers Wronskian, with the arithmetic derivative D
(D(p) = 1 on primes, Leibniz rule). Mathlib has no arithmetic derivative, so it is
defined here. The "repeated factors divide W" half ports exactly; the identity
W(a,b) = W(a,c) holds only when D(c) = D(a) + D(b), which fails in general.

- [x] `arithDeriv_zero`, `arithDeriv_one` — D(0) = D(1) = 0
- [x] `arithDeriv_prime_pow` — D(p^k) = k p^(k-1)
- [x] `arithDeriv_prime` — D(p) = 1
- [x] `arithDeriv_mul` — Leibniz rule, no coprimality needed
- [x] `powerful_dvd_arithDeriv` — powerful part divides D(n)
- [x] `powerful_mul_dvd_intWronskian` — P(a)P(b) divides W(a,b)
- [x] `intWronskian_sub` — W(a,c) − W(a,b) = a (D c − D a − D b)
- [x] `intWronskian_eq_iff` — W(a,c) = W(a,b) iff D additive on the triple
- [x] `arithDeriv_four`, `arithDeriv_eight`, `arithDeriv_nine` — D(4)=4, D(8)=12, D(9)=6
- [x] `arithDeriv_not_additive` — D is not additive
- [x] `arithDeriv_nonadditive_instance` — 1+8=9 breaks the identity
- [x] `powerful3_not_dvd_intWronskian_one_three` — three-way divisibility fails on 1+3=4
- [x] `powerful3_dvd_intWronskian_of_additive` — on additive triples P(a)P(b)P(c) divides W
- [x] `intWronskian_natAbs_le` — size bound on W
- [x] `two_mul_arithDeriv_le` — 2 D(n) ≤ Ω(n) n
- [x] `two_pow_cardFactors_le` — 2^Ω(n) ≤ n
- [x] `cardFactors_le_log` — Ω(n) ≤ log2 n
- [x] `additive_triple_le_wronskian` — abc ≤ W rad(abc) on additive triples
- [x] `additive_triple_abc_Omega` — 2c ≤ max Ω rad(abc) on additive triples
- [x] `additive_triple_abc_log` — 2c ≤ log2(c) rad(abc) on additive triples
- [x] `dvd_arithDeriv_of_intWronskian_eq_zero` — W = 0 forces a | D a, b | D b
- [x] `intWronskian_four_27` — W(4,27) = 0, so W ≠ 0 is a real hypothesis
- [x] `additive_triple_sat` — witness 11+14=25, W = 85
- [x] `additive_triple_sat_conclusions` — theorems applied to 11+14=25

### Shadows/AbcAlmostAll (8 theorems)

- [x] `powerful_le_sq` — powerful part bounded by square divisor
- [x] `exception_powerful` — exceptions have powerful part above T
- [x] `card_badC_le_sum` — count bad c by square divisors
- [x] `sum_inv_sq_le` — telescoping bound on inverse squares
- [x] `card_badC_le` — bad c count ≤ 2N/(floor sqrt T + 1)
- [x] `card_exceptionPairs_le_mul` — at most N pairs per bad c
- [x] `card_exceptions_le` — abc for almost all triples
- [x] `exceptionPairs_nonempty` — exceptional set nonempty (1+8=9)

### Shadows/AbcAlmostAllMono (2 theorems)

- [x] `exceptionPairsFn_subset` — c-dependent exceptions split into box plus fixed
- [x] `card_exceptionsFn_le` — almost-all bound for monotone thresholds

---

## 3. Boundary (what provably fails, and how far real triples go)

### Shadows/AbcBoundary (5 theorems)

- [x] `three_pow_two_pow` — 3^(2^(n+1)) ≡ 1 mod 2^(n+3)
- [x] `boundary_family` — explicit family with rad(abc) ≤ 6m
- [x] `no_constant_abc` — abc with ε = 0 is false
- [x] `powerful_unbounded` — powerful part unbounded over triples
- [x] `naive_powerful_bound_false` — naive P(c) bound false at ε = 1/2

### Shadows/QualityBank (7 theorems)

- [x] `rad_prime_pow` — rad of prime power is prime
- [x] `rad_prime` — rad of prime is itself
- [x] `lt_quality_of_pow_lt` — integer certificate gives quality bound
- [x] `quality_1_8_9` — quality of 1+8=9 exceeds 6/5
- [x] `quality_3_125_128` — quality of 3+125=128 exceeds 7/5
- [x] `quality_reyssat` — Reyssat triple quality exceeds 8/5
- [x] `exists_quality_gt_one` — some triple has quality above one

---

## 4. Exact reformulations (proved equivalences; they move no open content)

### Core/Delta (4 theorems)

- [x] `delta_eq` — delta is log of c/rad
- [x] `log_c_decomp` — log c = log rad + delta
- [x] `abc_iff_delta` — per-instance abc inequality iff delta bound
- [x] `abc_iff_delta_sat` — equivalence hypotheses satisfiable

### Shadows/AbcCounting (2 theorems, 1 open node)

- [x] `abc_iff_finiteExceptions` — abc iff finitely many exceptions
- [x] `exceptions_nonempty` — level-1/5 exceptions nonempty
- [ ] `FiniteExceptions` — finitely many exceptions at every level. OPEN.
  **Equivalent** to abc (`abc_iff_finiteExceptions`).

### Shadows/PowerfulSplit (12 theorems, 2 open nodes)

- [x] `coprime_a_c` — a coprime to c
- [x] `coprime_b_c` — b coprime to c
- [x] `rad_abc_split` — rad(abc) = rad a rad b rad c
- [x] `powerful_mul_rad` — c = P(c) times rad c
- [x] `abc_triple_iff_split` — per-triple abc iff split bound
- [x] `abc_iff_powerfulSplit` — abc iff PowerfulSplitBound
- [x] `powerfulSplit_sat` — radicals of 1, 8, 9, 72
- [x] `powerful_eq_prod` — powerful part as prime product
- [x] `log_powerful_eq_excess` — log powerful part equals local excess
- [x] `excess_nine` — excess of 9 is log 3
- [x] `split_const_pos` — split constant is positive
- [x] `abc_iff_localExcess` — abc iff LocalExcessBound
- [ ] `PowerfulSplitBound` — P(c) ≤ C rad a rad b rad(abc)^ε. OPEN.
  **Equivalent** to abc (`abc_iff_powerfulSplit`).
- [ ] `LocalExcessBound` — local excess ≤ log rad a + log rad b + ε log rad(abc) + C. OPEN.
  **Equivalent** to abc (`abc_iff_localExcess`).

### Reductions/IntegerAdelic (5 theorems)

- [x] `log_eq_sum_factorization` — log n as weighted prime sum
- [x] `integerAdelic_pos` — archimedean side equals log n
- [x] `integerAdelic_neg` — non-archimedean side equals log n
- [x] `integerAdelic_nonvacuous` — n = 12 gives nonzero sides
- [x] `abc_iff_integerAdelic` — abc iff non-archimedean adelic bound

### Reductions/WeilEncoding (6 theorems)

- [x] `num_den_div` — coprime fraction already in lowest terms
- [x] `point_cases` — rational points come from coprime triples
- [x] `abc_log_triple` — abc in log form per triple
- [x] `weil_heightHypothesis_iff_abc` — (H) on Weil encoding iff abc
- [x] `weilEncoding_witness` — 1+8=9 encodes to 1/9
- [x] `productFormulaRoute_iff_abc` — product-formula route iff abc — NEW

---

## 5. Conditional (theorems with an open statement as hypothesis)

### Shadows/AbcConsequences (4 theorems, all assume `AbcConjecture`)

- [x] `abc_pow_bound` — abc gives c ≤ C rad^(n+1)
- [x] `abc_radical_sq` — abc gives c ≤ C rad^2
- [x] `abc_radical_cube` — abc gives c ≤ C rad^3
- [x] `abc_triple_product` — abc gives abc ≤ C rad^6

### Shadows/FreySzpiro (7 theorems, 2 open nodes)

- [x] `freyCurve_Δ` — Frey discriminant is 16 a²b²c²
- [x] `freyCurve_Δ_witness` — Frey discriminant of 1+8=9
- [x] `abc_iff_weakAbc_one` — abc is WeakAbc 1
- [x] `c_le_two_mul` — c ≤ 2ab for positive triples
- [x] `abc_implies_freySzpiro` — abc implies Frey–Szpiro
- [x] `freySzpiro_implies_weakAbc` — Frey–Szpiro implies WeakAbc 3/2
- [x] `abc_implies_weakAbc_three_halves` — abc implies WeakAbc 3/2
- [ ] `FreySzpiro` — 16(abc)² ≤ C rad(abc)^(6+ε). OPEN. **Implied** by abc
  (`abc_implies_freySzpiro`), i.e. weaker; it in turn implies `WeakAbc (3/2)`
  (`freySzpiro_implies_weakAbc`).
- [ ] `WeakAbc θ` — c ≤ C rad(abc)^(θ+ε). OPEN (no θ proved here). `θ = 1`:
  **equivalent** to abc (`abc_iff_weakAbc_one`, definitional); `θ = 3/2`:
  **implied** by abc, weaker (`abc_implies_weakAbc_three_halves`).

### Reductions/AbcFromH (3 theorems)

- [x] `exp_log_bridge` — log bound exponentiates to abc shape
- [x] `abc_of_heightHypothesis` — encoding plus (H) implies abc
- [x] `heightHypothesis_trivial_false` — (H) false on trivial encoding

### Reductions/HeightPipeline (5 theorems, 1 open node)

- [x] `balanced_pos` — balanced section has pos = P
- [x] `balanced_neg` — balanced section has neg = P
- [x] `abc_of_productFormulaRoute` — product-formula route implies abc
- [x] `productFormulaRoute_of_heightHypothesis` — (H) on encoding implies route
- [x] `abc_of_heightHypothesis_viaPF` — (H) implies abc via route
- [ ] `ProductFormulaRoute` — per-triple adelic object with radical bound. OPEN.
  **Equivalent** to abc (`productFormulaRoute_iff_abc`): it implies abc, and abc
  gives (H) on the Weil encoding, which gives the route.

---

## 6. Support (infrastructure, engine, negative results)

### Conjecture/Radical (5 theorems)

- [x] `rad_dvd` — radical divides n
- [x] `rad_pos` — radical is positive
- [x] `rad_ne_zero` — radical is nonzero
- [x] `rad_le_self` — radical at most n
- [x] `rad_mul_coprime` — radical multiplicative on coprime factors

### Core/ConditionalBound (2 theorems)

- [x] `height_guided_bound` — quadratic scaling gives m² bound
- [x] `height_guided_bound_sat` — hypotheses satisfiable

### Core/QuadraticHeight (3 theorems)

- [x] `map_zero` — quadratic height vanishes at zero
- [x] `map_neg` — quadratic height is even
- [x] `vanishes_of_finite` — vanishes identically on finite groups

### Engine/Slope (5 theorems)

- [x] `slope_le_max` — total slope at most max bound
- [x] `min_le_slope` — total slope at least min bound
- [x] `slope_le_max_sat` — witness for max bound
- [x] `min_le_slope_sat` — witness for min bound
- [x] `slope_mem_Icc` — total slope between extremal slopes

### Engine/HNPolygon (10 theorems)

- [x] `mediant_lower` — mediant above smaller slope
- [x] `mediant_upper` — mediant below larger slope
- [x] `mediant_mem_Icc` — mediant lies between slopes
- [x] `left_le_mediant_iff` — left slope below mediant iff ordered
- [x] `mediant_le_right_iff` — mediant below right iff ordered
- [x] `totalRank_pos` — total rank is positive
- [x] `subRank_pos` — nonempty sub-family has positive rank
- [x] `slope_mem_Icc_subComplement` — total slope between sub and complement
- [x] `subSlope_le_iff_le_complementSlope` — destabilization duality
- [x] `subComplement_sat` — witness configuration on Fin 2

### Engine/Semistable (7 theorems)

- [x] `subSlope_carrier` — whole-carrier slope is total slope
- [x] `subSlope_eq_of_constant` — constant slope on every sub-family
- [x] `slope_eq_of_constant` — constant-slope total slope is μ
- [x] `semistable_of_constant_slope` — constant-slope configs are semistable
- [x] `semistable_iff_quotient` — semistability via quotient slopes
- [x] `exSemistable_semistable` — semistable witness exists
- [x] `exConfig_not_semistable` — non-semistable witness exists

### Negative/NoFiniteFieldHeight (2 theorems)

- [x] `finite_quadratic_height_vanishes` — no nonzero quadratic height on finite groups
- [x] `no_nontrivial_witness` — hypothesis satisfiable by zero height

### Reductions/ProductFormula (1 theorem)

- [x] `logc_le_of_productFormula` — chained bounds give height inequality

### Reductions/ProductFormulaObject (4 theorems)

- [x] `pos_eq_neg` — product formula forces pos = neg
- [x] `logc_le_of_adelic` — single global section gives height bound
- [x] `exAdelic_pos_eq_one` — witness section has pos = 1
- [x] `exAdelic_nonvacuous` — bridge equates nonzero quantities
