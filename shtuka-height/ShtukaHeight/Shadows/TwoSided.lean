/-
Copyright (c) 2026. Released under Apache 2.0.
-/
import ShtukaHeight.Shadows.FreySzpiro
import ShtukaHeight.Shadows.PowerfulSplit

/-!
# The two-sided defect: all three powerful parts must be large at once

`abc_defect` bounds `c` by the powerful part of `c` alone:  `c ≤ P(c) · rad(abc)`.
Since `c = a + b ≤ 2ab`, there is a second, independent bound that uses the
powerful parts of `a` and `b`:

  `c ≤ 2 · P(a) · P(b) · rad(abc)`                       (`abc_twoSided`)

because `ab = P(a) P(b) · rad a · rad b` and `rad a · rad b ≤ rad(abc)`.
So for a coprime triple

  `c ≤ min( P(c), 2 P(a) P(b) ) · rad(abc)`.

Unconditional consequences:
* `a` and `b` both squarefree ⟹ `c ≤ 2 · rad(abc)` (`abc_twoSquarefree`);
* `P(a) · P(b) ≤ K` ⟹ `c ≤ 2K · rad(abc)` (`abc_boundedTwoSided`).

**Where the difficulty lives.**  A counterexample to abc needs `P(c)` AND
`P(a) P(b)` both large relative to `rad(abc)^ε`.  `TwoSidedBound` states the
opposite — that this never happens — and `abc_of_twoSidedBound` proves it implies
abc.  `TwoSidedBound` is a `def : Prop` (OPEN, asserts nothing); it is a
*sufficient* strengthening of abc, not a proved equivalent.

All theorems are gap-free (standard three axioms).
-/

namespace ShtukaHeight.Shadows

open ShtukaHeight.Conjecture

/-- **Two-sided defect.**  `c ≤ 2 · P(a) · P(b) · rad(abc)` for every coprime triple. -/
theorem abc_twoSided {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c)
    (hab : Nat.Coprime a b) :
    c ≤ 2 * (a / rad a) * (b / rad b) * rad (a * b * c) := by
  have h1 : c ≤ 2 * a * b := c_le_two_mul ha hb hsum
  have e : a * b = (a / rad a) * (b / rad b) * (rad a * rad b) := by
    have ha' := powerful_mul_rad a
    have hb' := powerful_mul_rad b
    calc a * b = (a / rad a * rad a) * (b / rad b * rad b) := by rw [ha', hb']
      _ = (a / rad a) * (b / rad b) * (rad a * rad b) := by ring
  have hr : rad a * rad b ≤ rad (a * b * c) := by
    rw [rad_abc_split hsum hab]
    exact Nat.le_mul_of_pos_right _ (rad_pos c)
  calc c ≤ 2 * a * b := h1
    _ = 2 * (a * b) := by ring
    _ = 2 * ((a / rad a) * (b / rad b) * (rad a * rad b)) := by rw [e]
    _ ≤ 2 * ((a / rad a) * (b / rad b) * rad (a * b * c)) := by gcongr
    _ = 2 * (a / rad a) * (b / rad b) * rad (a * b * c) := by ring

/-- `a` squarefree ⟹ its powerful part is `1`. -/
theorem powerful_of_squarefree {n : ℕ} (hn : Squarefree n) : n / rad n = 1 := by
  have hrad : rad n = n := by
    have h := Nat.prod_primeFactors_of_squarefree hn
    simpa [rad] using h
  rw [hrad]
  exact Nat.div_self (Nat.pos_of_ne_zero hn.ne_zero)

/-- **Unconditional abc when `a` and `b` are both squarefree**: `c ≤ 2 · rad(abc)`. -/
theorem abc_twoSquarefree {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c)
    (hab : Nat.Coprime a b) (hsa : Squarefree a) (hsb : Squarefree b) :
    c ≤ 2 * rad (a * b * c) := by
  have h := abc_twoSided ha hb hsum hab
  rw [powerful_of_squarefree hsa, powerful_of_squarefree hsb] at h
  simpa using h

/-- **Bounded two-sided powerful part**: `P(a) · P(b) ≤ K ⟹ c ≤ 2K · rad(abc)`. -/
theorem abc_boundedTwoSided {a b c K : ℕ} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c)
    (hab : Nat.Coprime a b) (hK : (a / rad a) * (b / rad b) ≤ K) :
    c ≤ 2 * K * rad (a * b * c) := by
  have h := abc_twoSided ha hb hsum hab
  calc c ≤ 2 * (a / rad a) * (b / rad b) * rad (a * b * c) := h
    _ = 2 * ((a / rad a) * (b / rad b)) * rad (a * b * c) := by ring
    _ ≤ 2 * K * rad (a * b * c) := by gcongr

/-- The combined bound: `c ≤ min(P(c), 2 P(a) P(b)) · rad(abc)`. -/
theorem abc_minPowerful {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c)
    (hab : Nat.Coprime a b) :
    c ≤ min (c / rad c) (2 * (a / rad a) * (b / rad b)) * rad (a * b * c) := by
  rcases le_total (c / rad c) (2 * (a / rad a) * (b / rad b)) with h | h
  · rw [min_eq_left h]; exact abc_defect ha hb hsum
  · rw [min_eq_right h]; exact abc_twoSided ha hb hsum hab

/-- Non-vacuity beyond `abc_squarefree`: `1 + 3 = 4` has `a, b` squarefree, `c = 4`
NOT squarefree, and `c ≤ 2 · rad(12)`. -/
theorem abc_twoSquarefree_sat :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b ∧ Squarefree a ∧
      Squarefree b ∧ ¬ Squarefree c ∧ c ≤ 2 * rad (a * b * c) := by
  refine ⟨1, 3, 4, one_pos, by norm_num, rfl, Nat.coprime_one_left 3, squarefree_one,
    Nat.prime_three.squarefree, by decide, ?_⟩
  exact abc_twoSquarefree one_pos (by norm_num) rfl (Nat.coprime_one_left 3) squarefree_one
    Nat.prime_three.squarefree

/-- **Statement (OPEN, asserts nothing).**  The two-sided bound: for every `ε`
there is `C` such that every coprime triple has `min(P(c), 2 P(a) P(b)) ≤ C · rad(abc)^ε`. -/
def TwoSidedBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      ((min (c / rad c) (2 * (a / rad a) * (b / rad b)) : ℕ) : ℝ) ≤
        C * (rad (a * b * c) : ℝ) ^ ε

/-- **The two-sided bound implies abc.** -/
theorem abc_of_twoSidedBound : TwoSidedBound → AbcConjecture := by
  intro h ε hε
  obtain ⟨C, hC⟩ := h ε hε
  refine ⟨C, fun a b c ha hb hsum hab => ?_⟩
  have hR : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos _
  have h1 : c ≤ min (c / rad c) (2 * (a / rad a) * (b / rad b)) * rad (a * b * c) :=
    abc_minPowerful ha hb hsum hab
  have h2 : (c : ℝ) ≤
      ((min (c / rad c) (2 * (a / rad a) * (b / rad b)) : ℕ) : ℝ) * (rad (a * b * c) : ℝ) := by
    exact_mod_cast h1
  have h3 := hC a b c ha hb hsum hab
  calc (c : ℝ) ≤ _ := h2
    _ ≤ C * (rad (a * b * c) : ℝ) ^ ε * (rad (a * b * c) : ℝ) :=
        mul_le_mul_of_nonneg_right h3 hR.le
    _ = C * (rad (a * b * c) : ℝ) ^ (1 + ε) := by
        rw [Real.rpow_add hR, Real.rpow_one]; ring

end ShtukaHeight.Shadows
