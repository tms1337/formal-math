/-
Copyright (c) 2026. Released under Apache 2.0.
-/
import ShtukaHeight.Shadows.QualityBank

/-!
# The counting form of abc (idea 2)

abc is equivalent to: for every `ε > 0` only **finitely many** coprime triples
`a + b = c` have `rad(abc)^(1+ε) < c` (equivalently, quality `q > 1 + ε`, since
`rad(abc) ≥ 2` for every triple).

* `⟸`: take `C` above the largest `c` among the finitely many exceptions.
* `⟹`: apply abc at `ε/2`.  An exception has `rad^(1+ε) < c ≤ C·rad^(1+ε/2)`,
  so `rad^(ε/2) < C`, so `rad < C^(2/ε)`, so `c` is bounded, so `a, b, c` lie in a
  finite box.

`exists_quality_gt_one` (QualityBank) shows the exceptional sets are not all
empty, so the finiteness is a genuine statement.  `FiniteExceptions` is a
`def : Prop` (OPEN, asserts nothing); the equivalence is a gap-free theorem.
-/

namespace ShtukaHeight.Shadows

open ShtukaHeight.Conjecture

/-- A coprime triple of positive integers with `a + b = c`, as `(a, b, c)`. -/
def ValidTriple (t : ℕ × ℕ × ℕ) : Prop :=
  0 < t.1 ∧ 0 < t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ Nat.Coprime t.1 t.2.1

/-- The exceptional triples at level `ε`: `rad(abc)^(1+ε) < c`. -/
def exceptions (ε : ℝ) : Set (ℕ × ℕ × ℕ) :=
  {t | ValidTriple t ∧ (rad (t.1 * t.2.1 * t.2.2) : ℝ) ^ (1 + ε) < (t.2.2 : ℝ)}

/-- **Statement (OPEN, asserts nothing).**  Finitely many exceptions at every level. -/
def FiniteExceptions : Prop :=
  ∀ ε : ℝ, 0 < ε → (exceptions ε).Finite

/-- **Idea 2 (proved).**  abc is equivalent to the counting form. -/
theorem abc_iff_finiteExceptions : AbcConjecture ↔ FiniteExceptions := by
  constructor
  · -- abc ⟹ finitely many exceptions
    intro habc ε hε
    obtain ⟨C, hC⟩ := habc (ε / 2) (by positivity)
    set B : ℝ := C * (C ^ (2 / ε)) ^ (1 + ε / 2)
    set M : ℕ := ⌈B⌉₊
    apply ((Set.finite_Iic M).prod ((Set.finite_Iic M).prod (Set.finite_Iic M))).subset
    rintro ⟨a, b, c⟩ ⟨⟨ha, hb, hsum, hab⟩, hexc⟩
    simp only at hexc
    have hcb := hC a b c ha hb hsum hab
    have hR1 : (1 : ℝ) ≤ (rad (a * b * c) : ℝ) := by
      have := rad_pos (a * b * c); exact_mod_cast this
    set R : ℝ := (rad (a * b * c) : ℝ)
    have hR0 : (0 : ℝ) < R := by linarith
    have hsplit : R ^ (1 + ε) = R ^ (1 + ε / 2) * R ^ (ε / 2) := by
      rw [← Real.rpow_add hR0]; ring_nf
    have hA : (0 : ℝ) < R ^ (1 + ε / 2) := Real.rpow_pos_of_pos hR0 _
    -- `R^(ε/2) < C`
    have hRC : R ^ (ε / 2) < C := by
      have : R ^ (1 + ε / 2) * R ^ (ε / 2) < R ^ (1 + ε / 2) * C := by
        rw [← hsplit]; linarith
      exact lt_of_mul_lt_mul_left this hA.le
    have hE0 : (0 : ℝ) < R ^ (ε / 2) := Real.rpow_pos_of_pos hR0 _
    have hC0 : 0 < C := lt_trans hE0 hRC
    -- `R < C^(2/ε)`
    have hRlt : R < C ^ (2 / ε) := by
      have h := Real.rpow_lt_rpow hE0.le hRC (by positivity : (0 : ℝ) < 2 / ε)
      rwa [← Real.rpow_mul hR0.le, show ε / 2 * (2 / ε) = 1 by field_simp,
        Real.rpow_one] at h
    -- `c ≤ B`
    have hcB : (c : ℝ) ≤ B := by
      have hmono : R ^ (1 + ε / 2) ≤ (C ^ (2 / ε)) ^ (1 + ε / 2) :=
        Real.rpow_le_rpow hR0.le hRlt.le (by positivity)
      calc (c : ℝ) ≤ C * R ^ (1 + ε / 2) := hcb
        _ ≤ C * (C ^ (2 / ε)) ^ (1 + ε / 2) := mul_le_mul_of_nonneg_left hmono hC0.le
    have hcM : c ≤ M := Nat.cast_le.mp (hcB.trans (Nat.le_ceil B))
    simp only [Set.mem_prod, Set.mem_Iic]
    dsimp only at ha hb hsum
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · -- finitely many exceptions ⟹ abc
    intro hfin ε hε
    have hS := hfin ε hε
    set M : ℕ := hS.toFinset.sup (fun t => t.2.2)
    refine ⟨max 1 (M : ℝ), fun a b c ha hb hsum hab => ?_⟩
    have hR1 : (1 : ℝ) ≤ (rad (a * b * c) : ℝ) := by
      have := rad_pos (a * b * c); exact_mod_cast this
    set R : ℝ := (rad (a * b * c) : ℝ)
    have hP1 : (1 : ℝ) ≤ R ^ (1 + ε) := Real.one_le_rpow hR1 (by linarith)
    by_cases hexc : R ^ (1 + ε) < (c : ℝ)
    · -- an exception: `c ≤ M`
      have hmem : (a, b, c) ∈ hS.toFinset := by
        rw [Set.Finite.mem_toFinset]; exact ⟨⟨ha, hb, hsum, hab⟩, hexc⟩
      have hcM : c ≤ M := Finset.le_sup (f := fun t : ℕ × ℕ × ℕ => t.2.2) hmem
      calc (c : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcM
        _ ≤ max 1 (M : ℝ) := le_max_right _ _
        _ = max 1 (M : ℝ) * 1 := (mul_one _).symm
        _ ≤ max 1 (M : ℝ) * R ^ (1 + ε) :=
          mul_le_mul_of_nonneg_left hP1 (le_trans zero_le_one (le_max_left _ _))
    · -- not an exception: `c ≤ R^(1+ε)`
      push Not at hexc
      calc (c : ℝ) ≤ R ^ (1 + ε) := hexc
        _ = 1 * R ^ (1 + ε) := (one_mul _).symm
        _ ≤ max 1 (M : ℝ) * R ^ (1 + ε) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)

/-- Non-vacuity: the level-`1/5` exceptional set is nonempty (it contains
`1 + 8 = 9`, with `rad(abc)^(6/5) = 6^(6/5) < 9`). -/
theorem exceptions_nonempty : (exceptions (1 / 5)).Nonempty := by
  refine ⟨(1, 8, 9), ⟨one_pos, by norm_num, rfl, Nat.coprime_one_left 8⟩, ?_⟩
  simp only
  have hq := quality_1_8_9
  rw [quality, powerfulSplit_sat.2.2.2] at hq
  have hlog6 : (0 : ℝ) < Real.log 6 := Real.log_pos (by norm_num)
  have h6 : (0 : ℝ) < ((6 : ℕ) : ℝ) := by norm_num
  rw [powerfulSplit_sat.2.2.2, ← Real.log_lt_log_iff (Real.rpow_pos_of_pos h6 _) (by norm_num),
    Real.log_rpow h6]
  push_cast at hq ⊢
  rw [lt_div_iff₀ hlog6] at hq
  linarith

end ShtukaHeight.Shadows
