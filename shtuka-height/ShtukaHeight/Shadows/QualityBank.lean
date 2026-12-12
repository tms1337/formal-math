/-
Copyright (c) 2026. Released under Apache 2.0.
-/
import ShtukaHeight.Shadows.PowerfulSplit
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.GCD

/-!
# Witness bank: machine-checked high-quality abc triples (idea 9)

The quality of a triple is `q = log c / log rad(abc)`.  abc says `q ≤ 1 + ε` up to
finitely many exceptions; these witnesses show how far above `1` real triples go,
so any constant `C(ε)` must absorb them.

| triple                      | rad(abc) | proved bound |
|-----------------------------|----------|--------------|
| `1 + 8 = 9`                 | 6        | `q > 6/5`    |
| `3 + 125 = 128`             | 30       | `q > 7/5`    |
| `2 + 3^10 · 109 = 23^5`     | 15042    | `q > 8/5`    |

The last is Reyssat's triple, the highest known quality (`q ≈ 1.6299`).
Each bound reduces to an integer inequality `rad^num < c^den` checked by
`norm_num`.  All theorems are gap-free (standard three axioms).
-/

namespace ShtukaHeight.Shadows

open ShtukaHeight.Conjecture

/-- Quality of a triple: `log c / log rad(abc)`. -/
noncomputable def quality (a b c : ℕ) : ℝ :=
  Real.log c / Real.log (rad (a * b * c))

/-- `rad (p^k) = p` for a prime `p` and `k ≠ 0`. -/
theorem rad_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) : rad (p ^ k) = p := by
  rw [rad, Nat.primeFactors_prime_pow hk hp, Finset.prod_singleton]; rfl

/-- `rad p = p` for a prime `p`. -/
theorem rad_prime {p : ℕ} (hp : p.Prime) : rad p = p := by
  simpa using rad_prime_pow hp one_ne_zero

/-- Integer certificate ⟹ quality bound: if `1 < R` and `R^num < c^den` then
`num / den < log c / log R`. -/
theorem lt_quality_of_pow_lt {R c num den : ℕ} (hR : 1 < R) (hden : 0 < den)
    (h : R ^ num < c ^ den) :
    (num : ℝ) / den < Real.log c / Real.log R := by
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · rw [zero_pow hden.ne'] at h; exact absurd h (Nat.not_lt_zero _)
    · exact hc
  have hlogR : 0 < Real.log R := Real.log_pos (by exact_mod_cast hR)
  have hRpos : (0 : ℝ) < (R : ℝ) ^ num := by positivity
  have hlt : Real.log ((R : ℝ) ^ num) < Real.log ((c : ℝ) ^ den) :=
    Real.log_lt_log hRpos (by exact_mod_cast h)
  rw [Real.log_pow, Real.log_pow] at hlt
  rw [div_lt_div_iff₀ (by exact_mod_cast hden) hlogR]
  linarith

/-- `1 + 8 = 9`: `rad(abc) = 6` and `q > 6/5`. -/
theorem quality_1_8_9 : (6 : ℝ) / 5 < quality 1 8 9 := by
  have hR : rad (1 * 8 * 9) = 6 := powerfulSplit_sat.2.2.2
  rw [quality, hR]
  exact_mod_cast lt_quality_of_pow_lt (R := 6) (c := 9) (num := 6) (den := 5)
    (by norm_num) (by norm_num) (by norm_num)

/-- `3 + 125 = 128`: `rad(abc) = 30` and `q > 7/5`. -/
theorem quality_3_125_128 : (7 : ℝ) / 5 < quality 3 125 128 := by
  have hR : rad (3 * 125 * 128) = 30 := by
    rw [rad_abc_split (by norm_num : 3 + 125 = 128) (by norm_num),
      rad_prime Nat.prime_three, show (125 : ℕ) = 5 ^ 3 by norm_num,
      rad_prime_pow Nat.prime_five (by norm_num), show (128 : ℕ) = 2 ^ 7 by norm_num,
      rad_prime_pow Nat.prime_two (by norm_num)]
  rw [quality, hR]
  exact_mod_cast lt_quality_of_pow_lt (R := 30) (c := 128) (num := 7) (den := 5)
    (by norm_num) (by norm_num) (by norm_num)

/-- **Reyssat's triple** `2 + 3^10 · 109 = 23^5`: `rad(abc) = 15042` and `q > 8/5`. -/
theorem quality_reyssat : (8 : ℝ) / 5 < quality 2 (3 ^ 10 * 109) (23 ^ 5) := by
  have h109 : Nat.Prime 109 := by norm_num
  have h23 : Nat.Prime 23 := by norm_num
  have hb : rad (3 ^ 10 * 109) = 3 * 109 := by
    rw [rad_mul_coprime (Nat.Coprime.pow_left 10 (by norm_num)),
      rad_prime_pow Nat.prime_three (by norm_num), rad_prime h109]
  have hR : rad (2 * (3 ^ 10 * 109) * 23 ^ 5) = 15042 := by
    rw [rad_abc_split (by norm_num) (by norm_num), rad_prime Nat.prime_two, hb,
      rad_prime_pow h23 (by norm_num)]
  rw [quality, hR]
  exact_mod_cast lt_quality_of_pow_lt (R := 15042) (c := 23 ^ 5) (num := 8) (den := 5)
    (by norm_num) (by norm_num) (by norm_num)

/-- Quality above `1` occurs (the input the counting form needs). -/
theorem exists_quality_gt_one :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b ∧ 1 < quality a b c :=
  ⟨1, 8, 9, one_pos, by norm_num, rfl, Nat.coprime_one_left 8,
    lt_trans (by norm_num) quality_1_8_9⟩

end ShtukaHeight.Shadows
