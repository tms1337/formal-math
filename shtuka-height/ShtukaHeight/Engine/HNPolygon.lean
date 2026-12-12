/-
Copyright (c) 2026. Released under Apache 2.0.
-/
import Mathlib.Tactic.Linarith
import ShtukaHeight.Engine.Slope

/-!
# Harder–Narasimhan slopes for finite weighted configurations

Builds on `Engine.Slope`.  A `WeightedConfig` packages a nonempty finite family
of pieces, each with positive `rank` and real `deg`; its *slope* is
`totalDeg / totalRank`.  The arithmetic model of a finite direct sum of vector
bundles `(rank, degree)`.

For any nonempty proper sub-family `t ⊆ carrier` with nonempty complement, the
total slope is the two-term **mediant** of the slopes of `t` and its complement,
hence lies between them (`slope_mem_Icc_subComplement`).  As an immediate
consequence a sub-family is non-destabilizing exactly when its complementary
quotient is (`subSlope_le_iff_le_complementSlope`) — the structural duality at
the heart of the Harder–Narasimhan picture.

All results are gap-free `theorem`s (axioms = the standard three) and
non-vacuous: `WeightedConfig (Fin 2)` is `Inhabited` and `subComplement_sat`
exhibits concrete data meeting every hypothesis of the headline.
-/

namespace ShtukaHeight.Engine

open Finset

/-! ## Two-term mediant inequalities -/

/-- Mediant, lower half: `a/p ≤ b/q` forces `a/p ≤ (a+b)/(p+q)`. -/
theorem mediant_lower {a b p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : a / p ≤ b / q) : a / p ≤ (a + b) / (p + q) := by
  have hpq : 0 < p + q := add_pos hp hq
  rw [div_le_div_iff₀ hp hq] at h
  rw [div_le_div_iff₀ hp hpq]
  nlinarith [h]

/-- Mediant, upper half: `a/p ≤ b/q` forces `(a+b)/(p+q) ≤ b/q`. -/
theorem mediant_upper {a b p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : a / p ≤ b / q) : (a + b) / (p + q) ≤ b / q := by
  have hpq : 0 < p + q := add_pos hp hq
  rw [div_le_div_iff₀ hp hq] at h
  rw [div_le_div_iff₀ hpq hq]
  nlinarith [h]

/-- The mediant `(a+b)/(p+q)` lies between the two slopes `a/p` and `b/q`. -/
theorem mediant_mem_Icc {a b p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (a + b) / (p + q) ∈ Set.Icc (min (a / p) (b / q)) (max (a / p) (b / q)) := by
  rcases le_total (a / p) (b / q) with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact ⟨mediant_lower hp hq h, mediant_upper hp hq h⟩
  · rw [min_eq_right h, max_eq_left h]
    refine ⟨?_, ?_⟩
    · have := mediant_lower hq hp h
      rwa [add_comm b a, add_comm q p] at this
    · have := mediant_upper hq hp h
      rwa [add_comm b a, add_comm q p] at this

/-- `a/p ≤ (a+b)/(p+q) ↔ a/p ≤ b/q`. -/
theorem left_le_mediant_iff {a b p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    a / p ≤ (a + b) / (p + q) ↔ a / p ≤ b / q := by
  have hpq : 0 < p + q := add_pos hp hq
  rw [div_le_div_iff₀ hp hpq, div_le_div_iff₀ hp hq]
  constructor <;> intro h <;> nlinarith [h]

/-- `(a+b)/(p+q) ≤ b/q ↔ a/p ≤ b/q`. -/
theorem mediant_le_right_iff {a b p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (a + b) / (p + q) ≤ b / q ↔ a / p ≤ b / q := by
  have hpq : 0 < p + q := add_pos hp hq
  rw [div_le_div_iff₀ hpq hq, div_le_div_iff₀ hp hq]
  constructor <;> intro h <;> nlinarith [h]

/-! ## Weighted configurations and their slopes -/

/-- A finite weighted configuration: pieces indexed by a nonempty `carrier`,
each with positive `rank` and real `deg`.  Arithmetic model of a finite direct
sum of vector bundles. -/
structure WeightedConfig (ι : Type*) where
  /-- The (nonempty, finite) index set of pieces. -/
  carrier : Finset ι
  /-- Rank of each piece (positive on the carrier). -/
  rank : ι → ℝ
  /-- Degree of each piece. -/
  deg : ι → ℝ
  /-- Ranks are positive on the carrier. -/
  rank_pos : ∀ i ∈ carrier, 0 < rank i
  /-- The carrier is nonempty. -/
  carrier_nonempty : carrier.Nonempty

variable {ι : Type*}

namespace WeightedConfig

/-- Total rank `∑_{carrier} rank`. -/
def totalRank (C : WeightedConfig ι) : ℝ := ∑ i ∈ C.carrier, C.rank i

/-- Total degree `∑_{carrier} deg`. -/
def totalDeg (C : WeightedConfig ι) : ℝ := ∑ i ∈ C.carrier, C.deg i

/-- Slope `totalDeg / totalRank`. -/
noncomputable def slope (C : WeightedConfig ι) : ℝ := C.totalDeg / C.totalRank

/-- Rank of a sub-family `t`. -/
def subRank (C : WeightedConfig ι) (t : Finset ι) : ℝ := ∑ i ∈ t, C.rank i

/-- Degree of a sub-family `t`. -/
def subDeg (C : WeightedConfig ι) (t : Finset ι) : ℝ := ∑ i ∈ t, C.deg i

/-- Slope of a sub-family `t`. -/
noncomputable def subSlope (C : WeightedConfig ι) (t : Finset ι) : ℝ :=
  C.subDeg t / C.subRank t

theorem totalRank_pos (C : WeightedConfig ι) : 0 < C.totalRank :=
  Finset.sum_pos C.rank_pos C.carrier_nonempty

theorem subRank_pos (C : WeightedConfig ι) {t : Finset ι} (ht : t ⊆ C.carrier)
    (htne : t.Nonempty) : 0 < C.subRank t :=
  Finset.sum_pos (fun i hi => C.rank_pos i (ht hi)) htne

end WeightedConfig

/-! ## The sub/complement mediant and the destabilization duality -/

open WeightedConfig

/-- **Sub/complement mediant.**  For a nonempty proper sub-family `t` with
nonempty complement, the total slope lies between the slope of `t` and the slope
of its complement.  This is the mediant identity that underlies the entire
Harder–Narasimhan slope formalism. -/
theorem slope_mem_Icc_subComplement [DecidableEq ι] (C : WeightedConfig ι) {t : Finset ι}
    (ht : t ⊆ C.carrier) (htne : t.Nonempty) (hcne : (C.carrier \ t).Nonempty) :
    C.slope ∈ Set.Icc (min (C.subSlope t) (C.subSlope (C.carrier \ t)))
                      (max (C.subSlope t) (C.subSlope (C.carrier \ t))) := by
  have hp : 0 < C.subRank t := C.subRank_pos ht htne
  have hq : 0 < C.subRank (C.carrier \ t) := C.subRank_pos Finset.sdiff_subset hcne
  have hrank : C.totalRank = C.subRank t + C.subRank (C.carrier \ t) := by
    rw [WeightedConfig.totalRank, WeightedConfig.subRank, WeightedConfig.subRank,
        ← Finset.sum_sdiff ht, add_comm]
  have hdeg : C.totalDeg = C.subDeg t + C.subDeg (C.carrier \ t) := by
    rw [WeightedConfig.totalDeg, WeightedConfig.subDeg, WeightedConfig.subDeg,
        ← Finset.sum_sdiff ht, add_comm]
  have hslope : C.slope =
      (C.subDeg t + C.subDeg (C.carrier \ t)) /
      (C.subRank t + C.subRank (C.carrier \ t)) := by
    rw [WeightedConfig.slope, hdeg, hrank]
  rw [hslope, WeightedConfig.subSlope, WeightedConfig.subSlope]
  exact mediant_mem_Icc hp hq

/-- **Destabilization duality.**  A sub-family `t` has slope at most the total
slope exactly when the total slope is at most the slope of the complementary
quotient.  (Both sides are equivalent to `subSlope t ≤ subSlope (carrier \ t)`.)
This is the HN statement "a sub destabilizes iff its quotient does, oppositely". -/
theorem subSlope_le_iff_le_complementSlope [DecidableEq ι] (C : WeightedConfig ι) {t : Finset ι}
    (ht : t ⊆ C.carrier) (htne : t.Nonempty) (hcne : (C.carrier \ t).Nonempty) :
    C.subSlope t ≤ C.slope ↔ C.slope ≤ C.subSlope (C.carrier \ t) := by
  have hp : 0 < C.subRank t := C.subRank_pos ht htne
  have hq : 0 < C.subRank (C.carrier \ t) := C.subRank_pos Finset.sdiff_subset hcne
  have hrank : C.totalRank = C.subRank t + C.subRank (C.carrier \ t) := by
    rw [WeightedConfig.totalRank, WeightedConfig.subRank, WeightedConfig.subRank,
        ← Finset.sum_sdiff ht, add_comm]
  have hdeg : C.totalDeg = C.subDeg t + C.subDeg (C.carrier \ t) := by
    rw [WeightedConfig.totalDeg, WeightedConfig.subDeg, WeightedConfig.subDeg,
        ← Finset.sum_sdiff ht, add_comm]
  have hslope : C.slope =
      (C.subDeg t + C.subDeg (C.carrier \ t)) /
      (C.subRank t + C.subRank (C.carrier \ t)) := by
    rw [WeightedConfig.slope, hdeg, hrank]
  rw [WeightedConfig.subSlope, WeightedConfig.subSlope, hslope,
      left_le_mediant_iff hp hq, mediant_le_right_iff hp hq]

/-! ## Non-vacuity -/

/-- A concrete configuration on `Fin 2`: ranks `1,2`, degrees `1,4`. -/
def exConfig : WeightedConfig (Fin 2) where
  carrier := Finset.univ
  rank := ![1, 2]
  deg := ![1, 4]
  rank_pos := by intro i _; fin_cases i <;> norm_num
  carrier_nonempty := ⟨0, Finset.mem_univ 0⟩

instance : Inhabited (WeightedConfig (Fin 2)) := ⟨exConfig⟩

/-- Non-vacuity witness for `slope_mem_Icc_subComplement`: the config `exConfig`
with sub-family `{0}` and complement `{1}` satisfies every hypothesis. -/
theorem subComplement_sat :
    ∃ (C : WeightedConfig (Fin 2)) (t : Finset (Fin 2)),
      t ⊆ C.carrier ∧ t.Nonempty ∧ (C.carrier \ t).Nonempty ∧
      C.slope ∈ Set.Icc (min (C.subSlope t) (C.subSlope (C.carrier \ t)))
                        (max (C.subSlope t) (C.subSlope (C.carrier \ t))) := by
  refine ⟨exConfig, {0}, Finset.subset_univ _, Finset.singleton_nonempty 0,
    ⟨1, by decide⟩, ?_⟩
  exact slope_mem_Icc_subComplement exConfig (Finset.subset_univ _)
    (Finset.singleton_nonempty 0) ⟨1, by decide⟩

end ShtukaHeight.Engine

#print axioms ShtukaHeight.Engine.mediant_mem_Icc
#print axioms ShtukaHeight.Engine.slope_mem_Icc_subComplement
#print axioms ShtukaHeight.Engine.subSlope_le_iff_le_complementSlope
#print axioms ShtukaHeight.Engine.subComplement_sat
