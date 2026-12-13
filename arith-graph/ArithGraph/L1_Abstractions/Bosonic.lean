import Mathlib

/-!
# Bosonic local factors

A local factor `∑ a_k x^k` with `a_0 = 1` is bosonic when `x F'/F = ∑ c_k x^k` has `c ≥ 0`,
i.e. `k a_k = ∑_{j=1}^k c_j a_{k-j}` with non-negative `c`.
-/

namespace ArithGraph

/-- A local factor is bosonic when its logarithmic derivative has non-negative coefficients. -/
def IsBosonicLocal (a : ℕ → ℝ) : Prop :=
  a 0 = 1 ∧ ∃ c : ℕ → ℝ, (∀ k, 0 ≤ c k) ∧
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) * a k = ∑ j ∈ Finset.Icc 1 k, c j * a (k - j)

theorem geometric_bosonic (q : ℝ) (hq : 0 ≤ q) : IsBosonicLocal (fun k => q ^ k) := by
  refine ⟨by simp, fun j => q ^ j, fun k => pow_nonneg hq k, fun k _ => ?_⟩
  have h : ∀ j ∈ Finset.Icc 1 k, q ^ j * q ^ (k - j) = q ^ k := by
    intro j hj
    rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_Icc.mp hj).2]
  simp only
  rw [Finset.sum_congr rfl h, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]

theorem fermion_not_bosonic (c : ℝ) (hc : 0 < c) :
    ¬ IsBosonicLocal (fun k => if k = 0 then 1 else if k = 1 then c else 0) := by
  rintro ⟨-, d, hd, hrec⟩
  have h1 := hrec 1 le_rfl
  have h2 := hrec 2 (by norm_num)
  simp at h1
  simp [Finset.sum_Icc_succ_top] at h2
  nlinarith [hd 2]

theorem gcd_local (q : ℝ) : (fun k : ℕ => q ^ k * q ^ k) = fun k => (q ^ 2) ^ k := by
  funext k
  ring

end ArithGraph
