import ArithGraph.L3_Instances.Skolem
/-! Frozen red test for node `Skolem`. -/
open ArithGraph

#print axioms ArithGraph.skolem_order_one
#print axioms ArithGraph.fib_walks_zero_iff
#print axioms ArithGraph.skolemGraph_fib

-- contract
example (c u0 : ℤ) (k : ℕ) : geomSeq c u0 k = u0 * c ^ k := rfl
example : SkolemGraph = ∀ (N : ℕ) (M : Matrix (Fin N) (Fin N) ℤ) (i j : Fin N),
    ∃ (S : Finset ℕ) (P : Finset (ℕ × ℕ)), ∀ k : ℕ,
      (M ^ k) i j = 0 ↔ k ∈ S ∨ ∃ q ∈ P, 0 < q.2 ∧ q.1 ≤ k ∧ k % q.2 = q.1 % q.2 := rfl
example : ∀ c u0 : ℤ, (∃ k, geomSeq c u0 k = 0) ↔ (u0 = 0 ∨ c = 0) := skolem_order_one
example : ∀ n : ℕ, (fibM ^ n) 0 1 = 0 ↔ n = 0 := fib_walks_zero_iff
example : ∃ (S : Finset ℕ) (P : Finset (ℕ × ℕ)), ∀ k : ℕ,
    (fibM ^ k) 0 1 = 0 ↔ k ∈ S ∨ ∃ q ∈ P, 0 < q.2 ∧ q.1 ≤ k ∧ k % q.2 = q.1 % q.2 := skolemGraph_fib

-- NONVAC: an order-1 recurrence with a zero
example : ∃ k, geomSeq 0 5 k = 0 := (skolem_order_one 0 5).mpr (Or.inr rfl)
-- WITNESS: 3 * 2^k never vanishes
example : ¬ ∃ k, geomSeq 2 3 k = 0 := by rw [skolem_order_one]; norm_num
