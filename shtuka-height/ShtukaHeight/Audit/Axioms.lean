/-
Axiom audit.  Building this file prints the axioms each headline theorem
depends on.  A genuine, gap-free proof shows exactly:
  [propext, Classical.choice, Quot.sound]
Anything more (e.g. `sorryAx`) means the result is NOT closed.
-/
import ShtukaHeight.Core.ConditionalBound
import ShtukaHeight.Core.QuadraticHeight
import ShtukaHeight.Core.Delta
import ShtukaHeight.Engine.Slope
import ShtukaHeight.Engine.HNPolygon
import ShtukaHeight.Engine.Semistable
import ShtukaHeight.Negative.NoFiniteFieldHeight
import ShtukaHeight.Conjecture.Radical
import ShtukaHeight.Shadows.PolynomialAbc
import ShtukaHeight.Reductions.AbcFromH
import ShtukaHeight.Reductions.ProductFormula
import ShtukaHeight.Reductions.ProductFormulaObject
import ShtukaHeight.Reductions.HeightPipeline
import ShtukaHeight.Shadows.AbcSquarefree
import ShtukaHeight.Shadows.AbcConsequences
import ShtukaHeight.Shadows.PowerfulSplit
import ShtukaHeight.Shadows.AbcBoundary
import ShtukaHeight.Shadows.QualityBank
import ShtukaHeight.Shadows.AbcCounting
import ShtukaHeight.Reductions.IntegerAdelic
import ShtukaHeight.Reductions.WeilEncoding
import ShtukaHeight.Shadows.FreySzpiro
import ShtukaHeight.Shadows.TwoSided
import ShtukaHeight.Shadows.AbcAlmostAll
import ShtukaHeight.Shadows.AbcAlmostAllMono
import ShtukaHeight.Shadows.CubeFree
import ShtukaHeight.Shadows.IntegerWronskian

-- Core/ConditionalBound
#print axioms ShtukaHeight.height_guided_bound
#print axioms ShtukaHeight.height_guided_bound_sat
-- Negative/NoFiniteFieldHeight
#print axioms ShtukaHeight.finite_quadratic_height_vanishes
#print axioms ShtukaHeight.no_nontrivial_witness
-- Core/QuadraticHeight
#print axioms ShtukaHeight.QuadraticHeight.map_zero
#print axioms ShtukaHeight.QuadraticHeight.map_neg
#print axioms ShtukaHeight.QuadraticHeight.vanishes_of_finite
-- Core/Delta
#print axioms ShtukaHeight.delta_eq
#print axioms ShtukaHeight.log_c_decomp
#print axioms ShtukaHeight.abc_iff_delta
#print axioms ShtukaHeight.abc_iff_delta_sat
-- Engine/Slope
#print axioms ShtukaHeight.Engine.slope_le_max
#print axioms ShtukaHeight.Engine.min_le_slope
#print axioms ShtukaHeight.Engine.slope_le_max_sat
#print axioms ShtukaHeight.Engine.min_le_slope_sat
#print axioms ShtukaHeight.Engine.slope_mem_Icc
-- Conjecture/Radical (proved facts about the radical)
#print axioms ShtukaHeight.Conjecture.rad_dvd
#print axioms ShtukaHeight.Conjecture.rad_pos
#print axioms ShtukaHeight.Conjecture.rad_ne_zero
#print axioms ShtukaHeight.Conjecture.rad_le_self
#print axioms ShtukaHeight.Conjecture.rad_mul_coprime
-- Engine/HNPolygon
#print axioms ShtukaHeight.Engine.mediant_mem_Icc
#print axioms ShtukaHeight.Engine.slope_mem_Icc_subComplement
#print axioms ShtukaHeight.Engine.subSlope_le_iff_le_complementSlope
#print axioms ShtukaHeight.Engine.subComplement_sat
-- Engine/Semistable
#print axioms ShtukaHeight.Engine.subSlope_carrier
#print axioms ShtukaHeight.Engine.subSlope_eq_of_constant
#print axioms ShtukaHeight.Engine.slope_eq_of_constant
#print axioms ShtukaHeight.Engine.semistable_of_constant_slope
#print axioms ShtukaHeight.Engine.semistable_iff_quotient
#print axioms ShtukaHeight.Engine.exSemistable_semistable
#print axioms ShtukaHeight.Engine.exConfig_not_semistable
-- Shadows/PolynomialAbc (unconditional function-field abc)
#print axioms ShtukaHeight.Shadows.polynomial_abc_maxDeg
#print axioms ShtukaHeight.Shadows.polynomial_abc_degree_c
#print axioms ShtukaHeight.Shadows.polynomial_abc_sat
-- Reductions/AbcFromH (node N1: abc from H)
#print axioms ShtukaHeight.Reductions.exp_log_bridge
#print axioms ShtukaHeight.Reductions.abc_of_heightHypothesis
#print axioms ShtukaHeight.Reductions.heightHypothesis_trivial_false
-- Reductions/ProductFormula (Vojta-shaped product-formula skeleton)
#print axioms ShtukaHeight.Reductions.logc_le_of_productFormula
-- Reductions/ProductFormulaObject (single-global-section: bridge is derived)
#print axioms ShtukaHeight.Reductions.AdelicData.pos_eq_neg
#print axioms ShtukaHeight.Reductions.logc_le_of_adelic
#print axioms ShtukaHeight.Reductions.exAdelic_nonvacuous
-- Reductions/HeightPipeline (gap-free (H) -> AdelicData -> abc)
#print axioms ShtukaHeight.Reductions.abc_of_productFormulaRoute
#print axioms ShtukaHeight.Reductions.productFormulaRoute_of_heightHypothesis
#print axioms ShtukaHeight.Reductions.abc_of_heightHypothesis_viaPF
-- Shadows/AbcSquarefree (unconditional abc on squarefree family)
#print axioms ShtukaHeight.Shadows.rad_dvd_rad_of_dvd
#print axioms ShtukaHeight.Shadows.rad_c_dvd_rad_abc
#print axioms ShtukaHeight.Shadows.abc_defect
#print axioms ShtukaHeight.Shadows.abc_squarefree
#print axioms ShtukaHeight.Shadows.abc_squarefree_sat
-- Shadows/AbcSquarefree (node 1: bounded powerful part)
#print axioms ShtukaHeight.Shadows.abc_boundedPowerful
#print axioms ShtukaHeight.Shadows.abc_boundedPowerful_sat
-- Shadows/AbcConsequences (easy conditional shadows of abc)
#print axioms ShtukaHeight.Shadows.abc_pow_bound
#print axioms ShtukaHeight.Shadows.abc_radical_sq
#print axioms ShtukaHeight.Shadows.abc_radical_cube
#print axioms ShtukaHeight.Shadows.abc_triple_product
-- Shadows/PowerfulSplit (ideas 1 + 10: corrected obstruction, local excess)
#print axioms ShtukaHeight.Shadows.rad_abc_split
#print axioms ShtukaHeight.Shadows.abc_triple_iff_split
#print axioms ShtukaHeight.Shadows.abc_iff_powerfulSplit
#print axioms ShtukaHeight.Shadows.powerfulSplit_sat
#print axioms ShtukaHeight.Shadows.powerful_eq_prod
#print axioms ShtukaHeight.Shadows.log_powerful_eq_excess
#print axioms ShtukaHeight.Shadows.excess_nine
#print axioms ShtukaHeight.Shadows.abc_iff_localExcess
-- Shadows/AbcBoundary (ideas 3 + 6 + 8: where constant bounds die)
#print axioms ShtukaHeight.Shadows.three_pow_two_pow
#print axioms ShtukaHeight.Shadows.boundary_family
#print axioms ShtukaHeight.Shadows.no_constant_abc
#print axioms ShtukaHeight.Shadows.powerful_unbounded
#print axioms ShtukaHeight.Shadows.naive_powerful_bound_false
-- Shadows/QualityBank (idea 9: machine-checked high-quality triples)
#print axioms ShtukaHeight.Shadows.rad_prime_pow
#print axioms ShtukaHeight.Shadows.lt_quality_of_pow_lt
#print axioms ShtukaHeight.Shadows.quality_1_8_9
#print axioms ShtukaHeight.Shadows.quality_3_125_128
#print axioms ShtukaHeight.Shadows.quality_reyssat
#print axioms ShtukaHeight.Shadows.exists_quality_gt_one
-- Shadows/AbcCounting (idea 2: counting form)
#print axioms ShtukaHeight.Shadows.abc_iff_finiteExceptions
#print axioms ShtukaHeight.Shadows.exceptions_nonempty
-- Reductions/IntegerAdelic (idea 5: genuine integer product formula)
#print axioms ShtukaHeight.Reductions.log_eq_sum_factorization
#print axioms ShtukaHeight.Reductions.integerAdelic_pos
#print axioms ShtukaHeight.Reductions.integerAdelic_neg
#print axioms ShtukaHeight.Reductions.integerAdelic_nonvacuous
#print axioms ShtukaHeight.Reductions.abc_iff_integerAdelic
-- Reductions/WeilEncoding (idea 4: genuine geometric encoding, P^1 minus {0,1,inf})
#print axioms ShtukaHeight.Reductions.num_den_div
#print axioms ShtukaHeight.Reductions.point_cases
#print axioms ShtukaHeight.Reductions.abc_log_triple
#print axioms ShtukaHeight.Reductions.weil_heightHypothesis_iff_abc
#print axioms ShtukaHeight.Reductions.weilEncoding_witness
-- Shadows/FreySzpiro (inspiration rank 1: abc => Frey-Szpiro => abc(3/2))
#print axioms ShtukaHeight.Shadows.freyCurve_Δ
#print axioms ShtukaHeight.Shadows.freyCurve_Δ_witness
#print axioms ShtukaHeight.Shadows.c_le_two_mul
#print axioms ShtukaHeight.Shadows.abc_implies_freySzpiro
#print axioms ShtukaHeight.Shadows.freySzpiro_implies_weakAbc
#print axioms ShtukaHeight.Shadows.abc_implies_weakAbc_three_halves
-- Shadows/TwoSided (c <= 2ab: the powerful parts of a and b also pay for c)
#print axioms ShtukaHeight.Shadows.abc_twoSided
#print axioms ShtukaHeight.Shadows.powerful_of_squarefree
#print axioms ShtukaHeight.Shadows.abc_twoSquarefree
#print axioms ShtukaHeight.Shadows.abc_boundedTwoSided
#print axioms ShtukaHeight.Shadows.abc_minPowerful
#print axioms ShtukaHeight.Shadows.abc_twoSquarefree_sat
#print axioms ShtukaHeight.Shadows.abc_of_twoSidedBound
-- Shadows/AbcAlmostAll (abc for almost all triples, unconditional, elementary)
#print axioms ShtukaHeight.Shadows.powerful_le_sq
#print axioms ShtukaHeight.Shadows.exception_powerful
#print axioms ShtukaHeight.Shadows.card_badC_le_sum
#print axioms ShtukaHeight.Shadows.sum_inv_sq_le
#print axioms ShtukaHeight.Shadows.card_badC_le
#print axioms ShtukaHeight.Shadows.card_exceptionPairs_le_mul
#print axioms ShtukaHeight.Shadows.card_exceptions_le
#print axioms ShtukaHeight.Shadows.exceptionPairs_nonempty
-- Shadows/AbcAlmostAllMono (per-triple threshold version of almost-all)
#print axioms ShtukaHeight.Shadows.exceptionPairsFn_subset
#print axioms ShtukaHeight.Shadows.card_exceptionsFn_le
-- Reductions/WeilEncoding (route equivalence)
#print axioms ShtukaHeight.Reductions.productFormulaRoute_iff_abc
-- Shadows/CubeFree (cube-free ladder, unconditional)
#print axioms ShtukaHeight.Shadows.cubeExcess_eq_powerExcess_two
#print axioms ShtukaHeight.Shadows.self_le_rad_pow_mul_powerExcess
#print axioms ShtukaHeight.Shadows.self_le_rad_sq_mul_cubeExcess
#print axioms ShtukaHeight.Shadows.powFree_succ_iff_powerExcess_eq_one
#print axioms ShtukaHeight.Shadows.cubeFree_iff_cubeExcess_eq_one
#print axioms ShtukaHeight.Shadows.mul_pred_le_abc
#print axioms ShtukaHeight.Shadows.abc_ladder
#print axioms ShtukaHeight.Shadows.abc_cubeExcess
#print axioms ShtukaHeight.Shadows.abc_powFree_rung
#print axioms ShtukaHeight.Shadows.abc_cubeFree
#print axioms ShtukaHeight.Shadows.cubeFree_twelve
#print axioms ShtukaHeight.Shadows.cubeFree_oneEighty
#print axioms ShtukaHeight.Shadows.abc_cubeFree_sat_1_3_4
#print axioms ShtukaHeight.Shadows.abc_cubeFree_sat_4_5_9
#print axioms ShtukaHeight.Shadows.cubeExcess_seventyTwo
#print axioms ShtukaHeight.Shadows.abc_cubeExcess_sharp_1_8_9
-- Shadows/IntegerWronskian (arithmetic-derivative Wronskian)
#print axioms ShtukaHeight.Shadows.arithDeriv_zero
#print axioms ShtukaHeight.Shadows.arithDeriv_one
#print axioms ShtukaHeight.Shadows.arithDeriv_prime_pow
#print axioms ShtukaHeight.Shadows.arithDeriv_prime
#print axioms ShtukaHeight.Shadows.arithDeriv_mul
#print axioms ShtukaHeight.Shadows.powerful_dvd_arithDeriv
#print axioms ShtukaHeight.Shadows.powerful_mul_dvd_intWronskian
#print axioms ShtukaHeight.Shadows.intWronskian_sub
#print axioms ShtukaHeight.Shadows.intWronskian_eq_iff
#print axioms ShtukaHeight.Shadows.arithDeriv_four
#print axioms ShtukaHeight.Shadows.arithDeriv_eight
#print axioms ShtukaHeight.Shadows.arithDeriv_nine
#print axioms ShtukaHeight.Shadows.arithDeriv_not_additive
#print axioms ShtukaHeight.Shadows.arithDeriv_nonadditive_instance
#print axioms ShtukaHeight.Shadows.powerful3_not_dvd_intWronskian_one_three
#print axioms ShtukaHeight.Shadows.powerful3_dvd_intWronskian_of_additive
#print axioms ShtukaHeight.Shadows.intWronskian_natAbs_le
#print axioms ShtukaHeight.Shadows.two_mul_arithDeriv_le
#print axioms ShtukaHeight.Shadows.two_pow_cardFactors_le
#print axioms ShtukaHeight.Shadows.cardFactors_le_log
#print axioms ShtukaHeight.Shadows.additive_triple_le_wronskian
#print axioms ShtukaHeight.Shadows.additive_triple_abc_Omega
#print axioms ShtukaHeight.Shadows.additive_triple_abc_log
#print axioms ShtukaHeight.Shadows.dvd_arithDeriv_of_intWronskian_eq_zero
#print axioms ShtukaHeight.Shadows.intWronskian_four_27
#print axioms ShtukaHeight.Shadows.additive_triple_sat
#print axioms ShtukaHeight.Shadows.additive_triple_sat_conclusions
