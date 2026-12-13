import Mathlib

/-!
# A Lee–Yang counterexample

The positive multiplicative weight `1` on odd `n`, `3` on `n = 2 · odd`, `0` otherwise, has Euler
factor `1 + 3 · 2^{-s}` at `2`, which vanishes at `s = log₂ 3 + i π / log 2`, inside `Re s > 1`.
-/

namespace ArithGraph

open Complex

/-- The point `s = log₂ 3 + i π / log 2`. -/
noncomputable def counter_s : ℂ :=
  ((Real.log 3 / Real.log 2 : ℝ) : ℂ) + ((Real.pi / Real.log 2 : ℝ) : ℂ) * Complex.I

/-- Weight `1` on odd `n`, `3` on `n = 2 · odd`, `0` otherwise. -/
def counterWeight (n : ℕ) : ℝ := if n % 2 = 1 then 1 else if n % 4 = 2 then 3 else 0

theorem counter_factor_zero : (1 : ℂ) + 3 * (2 : ℂ) ^ (-counter_s) = 0 := by
  have hL2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hL2' : (Real.log 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL2
  have hlog : Complex.log 2 = (Real.log 2 : ℂ) := by
    rw [Complex.ofReal_log (by norm_num)]
    norm_num
  have hexp : Complex.log 2 * -counter_s = -(Real.log 3 : ℂ) + -(Real.pi * I) := by
    rw [hlog, counter_s]
    push_cast
    field_simp
    ring
  rw [Complex.cpow_def_of_ne_zero two_ne_zero, hexp, Complex.exp_add, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log (by norm_num), Complex.exp_neg,
    Complex.exp_pi_mul_I]
  push_cast
  norm_num

theorem one_lt_counter_s_re : 1 < counter_s.re := by
  simp only [counter_s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  rw [one_lt_div (Real.log_pos one_lt_two)]
  exact Real.log_lt_log (by norm_num) (by norm_num)

theorem counterWeight_nonneg (n : ℕ) : 0 ≤ counterWeight n := by
  unfold counterWeight
  split_ifs <;> norm_num

theorem counterWeight_eq (x : ℕ) :
    counterWeight x = if x % 4 = 1 ∨ x % 4 = 3 then 1 else if x % 4 = 2 then 3 else 0 := by
  unfold counterWeight
  split_ifs <;> first | rfl | omega

theorem counterWeight_mul {m n : ℕ} (h : Nat.Coprime m n) :
    counterWeight (m * n) = counterWeight m * counterWeight n := by
  rw [counterWeight_eq, counterWeight_eq m, counterWeight_eq n, Nat.mul_mod]
  have hne : ¬ (2 ∣ m ∧ 2 ∣ n) := by
    rintro ⟨hm, hn⟩
    have h2 := Nat.dvd_gcd hm hn
    rw [h.gcd_eq_one] at h2
    exact absurd (Nat.le_of_dvd one_pos h2) (by norm_num)
  rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with hm | hm | hm | hm <;>
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with hn | hn | hn | hn <;>
  simp only [hm, hn] <;> norm_num
  exact absurd ⟨by omega, by omega⟩ hne

end ArithGraph
