/-
Copyright (c) 2026. Released under Apache 2.0.
-/
import ShtukaHeight.Engine.HNPolygon

/-!
# Semistability of finite weighted configurations

Builds on `Engine.HNPolygon`.  A `WeightedConfig` is **semistable** when no
sub-family has slope exceeding the total slope.  Using the destabilization
duality `subSlope_le_iff_le_complementSlope`, semistability is equivalent to the
dual statement that every proper quotient has slope *at least* the total
(`semistable_iff_quotient`).

We also prove that any config whose degrees are a constant multiple of its ranks
is semistable (`semistable_of_constant_slope`), and we exhibit the predicate as
genuinely discriminating: `exSemistable` (constant slope) is semistable, while
`exConfig` (from `HNPolygon`) is provably **not** — so `Semistable` is neither
vacuous nor trivially always true.

All results are gap-free `theorem`s (axioms = the standard three).
-/

namespace ShtukaHeight.Engine

open Finset WeightedConfig

variable {ι : Type*}

/-- A configuration is **semistable** if every nonempty sub-family has slope at
most the total slope. -/
def Semistable (C : WeightedConfig ι) : Prop :=
  ∀ t : Finset ι, t ⊆ C.carrier → t.Nonempty → C.subSlope t ≤ C.slope

/-- The slope of the whole carrier is, definitionally, the total slope. -/
theorem subSlope_carrier (C : WeightedConfig ι) : C.subSlope C.carrier = C.slope := by
  simp only [WeightedConfig.subSlope, WeightedConfig.slope, WeightedConfig.subDeg,
    WeightedConfig.subRank, WeightedConfig.totalDeg, WeightedConfig.totalRank]

/-- On a config with constant slope `μ` (degrees a `μ`-multiple of ranks), every
nonempty sub-family has slope exactly `μ`. -/
theorem subSlope_eq_of_constant (C : WeightedConfig ι) {μ : ℝ}
    (hconst : ∀ i ∈ C.carrier, C.deg i = μ * C.rank i)
    {t : Finset ι} (ht : t ⊆ C.carrier) (htne : t.Nonempty) :
    C.subSlope t = μ := by
  have hsub : C.subDeg t = μ * C.subRank t := by
    rw [WeightedConfig.subDeg, WeightedConfig.subRank, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i hi => hconst i (ht hi))
  have hr : 0 < C.subRank t := C.subRank_pos ht htne
  rw [WeightedConfig.subSlope, hsub, mul_div_assoc, div_self (ne_of_gt hr), mul_one]

/-- A constant-slope config has total slope `μ`. -/
theorem slope_eq_of_constant (C : WeightedConfig ι) {μ : ℝ}
    (hconst : ∀ i ∈ C.carrier, C.deg i = μ * C.rank i) : C.slope = μ := by
  rw [← subSlope_carrier C]
  exact subSlope_eq_of_constant C hconst (le_refl _) C.carrier_nonempty

/-- **Constant-slope configs are semistable.**  (Arithmetic model of a direct
sum of equal-slope stable pieces being semistable.) -/
theorem semistable_of_constant_slope (C : WeightedConfig ι) {μ : ℝ}
    (hconst : ∀ i ∈ C.carrier, C.deg i = μ * C.rank i) : Semistable C := by
  intro t ht htne
  have h1 := subSlope_eq_of_constant C hconst ht htne
  have h2 := slope_eq_of_constant C hconst
  linarith [h1, h2]

/-- **Semistability via quotients.**  A config is semistable exactly when every
proper nonempty sub-family with nonempty complement has its *complementary
quotient* of slope at least the total.  This is the destabilization duality
`subSlope_le_iff_le_complementSlope` packaged as a characterization. -/
theorem semistable_iff_quotient [DecidableEq ι] (C : WeightedConfig ι) :
    Semistable C ↔
      ∀ t : Finset ι, t ⊆ C.carrier → t.Nonempty → (C.carrier \ t).Nonempty →
        C.slope ≤ C.subSlope (C.carrier \ t) := by
  constructor
  · intro hss t ht htne hcne
    exact (subSlope_le_iff_le_complementSlope C ht htne hcne).mp (hss t ht htne)
  · intro hquot t ht htne
    rcases eq_or_ne t C.carrier with rfl | hne
    · exact le_of_eq (subSlope_carrier C)
    · have hcne : (C.carrier \ t).Nonempty := by
        rw [Finset.sdiff_nonempty]
        exact fun hsub => hne (le_antisymm ht hsub)
      exact (subSlope_le_iff_le_complementSlope C ht htne hcne).mpr
        (hquot t ht htne hcne)

/-! ## Non-vacuity and non-triviality witnesses -/

/-- A constant-slope config on `Fin 2`: ranks `1,1`, degrees `2,2` (slope `2`). -/
def exSemistable : WeightedConfig (Fin 2) where
  carrier := Finset.univ
  rank := ![1, 1]
  deg := ![2, 2]
  rank_pos := by intro i _; fin_cases i <;> norm_num
  carrier_nonempty := ⟨0, Finset.mem_univ 0⟩

/-- `exSemistable` is semistable (witness that `Semistable` is satisfiable). -/
theorem exSemistable_semistable : Semistable exSemistable := by
  apply semistable_of_constant_slope exSemistable (μ := 2)
  intro i _; fin_cases i <;> norm_num [exSemistable]

/-- `exConfig` (ranks `1,2`, degrees `1,4`) is **not** semistable: the sub-family
`{1}` has slope `2` while the total slope is `5/3`.  Witness that `Semistable` is
not trivially always true. -/
theorem exConfig_not_semistable : ¬ Semistable exConfig := by
  intro hss
  have h := hss {1} (Finset.subset_univ _) (Finset.singleton_nonempty 1)
  simp only [WeightedConfig.subSlope, WeightedConfig.subDeg, WeightedConfig.subRank,
    WeightedConfig.slope, WeightedConfig.totalDeg, WeightedConfig.totalRank, exConfig,
    Finset.sum_singleton, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] at h
  norm_num at h

end ShtukaHeight.Engine

#print axioms ShtukaHeight.Engine.subSlope_carrier
#print axioms ShtukaHeight.Engine.subSlope_eq_of_constant
#print axioms ShtukaHeight.Engine.slope_eq_of_constant
#print axioms ShtukaHeight.Engine.semistable_of_constant_slope
#print axioms ShtukaHeight.Engine.semistable_iff_quotient
#print axioms ShtukaHeight.Engine.exSemistable_semistable
#print axioms ShtukaHeight.Engine.exConfig_not_semistable
