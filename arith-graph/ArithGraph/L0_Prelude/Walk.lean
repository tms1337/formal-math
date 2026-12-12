import Mathlib

/-!
# Walks of a natural number in the prime graph

A natural number `n ≠ 0` is a walk from `1`: one step of length `log p` along the edge of each
prime `p`, taken `v_p(n)` times. Its total length is `walkLen n`; the same walk with each
direction counted once is its `support`, the logarithm of the radical.
-/

namespace ArithGraph

open Real

/-- Total length of the walk of `n`: `∑_p v_p(n) · log p`. -/
noncomputable def walkLen (n : ℕ) : ℝ := ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p

/-- Length of the support of the walk: each prime direction counted once. -/
noncomputable def support (n : ℕ) : ℝ := ∑ p ∈ n.primeFactors, Real.log p

/-- The radical: product of the distinct primes of `n`. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- The walk of `n` closes up: its length is `log n` (product formula over `ℕ`). -/
theorem walkLen_eq_log {n : ℕ} (hn : n ≠ 0) : walkLen n = Real.log n := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).pos
    positivity

theorem support_eq_log_rad (n : ℕ) : support n = Real.log (rad n) := by
  rw [support, rad, Nat.cast_prod, Real.log_prod]
  intro p hp
  have := (Nat.prime_of_mem_primeFactors hp).pos
  positivity

theorem support_le_walkLen (n : ℕ) : support n ≤ walkLen n := by
  refine Finset.sum_le_sum fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
  have hn : n ≠ 0 := by rintro rfl; simp at hp
  have hv : (1 : ℝ) ≤ n.factorization p := by
    have := Nat.Prime.factorization_pos_of_dvd hpp hn (Nat.dvd_of_mem_primeFactors hp)
    exact_mod_cast this
  nlinarith

theorem one_le_rad (n : ℕ) : 1 ≤ rad n :=
  Finset.one_le_prod' fun _ hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le

end ArithGraph
