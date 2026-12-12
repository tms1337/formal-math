import ArithGraph.L0_Prelude.FibWalk

/-! # Skolem: zero sets of walk-count sequences

The order-one Skolem problem (geometric sequences) and the Fibonacci walk
instance of the Skolem–Mahler–Lech shape. -/

namespace ArithGraph

/-- An order-one linear recurrence: `u k = u0 * c ^ k`. -/
def geomSeq (c u0 : ℤ) (k : ℕ) : ℤ := u0 * c ^ k

/-- Skolem–Mahler–Lech shape for walk counts (statement only): the zero set of
`k ↦ (M ^ k) i j` is a finite set together with finitely many arithmetic
progressions. -/
def SkolemGraph : Prop :=
  ∀ (N : ℕ) (M : Matrix (Fin N) (Fin N) ℤ) (i j : Fin N),
    ∃ (S : Finset ℕ) (P : Finset (ℕ × ℕ)), ∀ k : ℕ,
      (M ^ k) i j = 0 ↔ k ∈ S ∨ ∃ q ∈ P, 0 < q.2 ∧ q.1 ≤ k ∧ k % q.2 = q.1 % q.2

theorem skolem_order_one (c u0 : ℤ) :
    (∃ k, geomSeq c u0 k = 0) ↔ (u0 = 0 ∨ c = 0) := by
  constructor
  · rintro ⟨k, hk⟩
    unfold geomSeq at hk
    rcases mul_eq_zero.mp hk with h | h
    · exact Or.inl h
    · exact Or.inr (pow_eq_zero_iff'.mp h).1
  · rintro (h | h)
    · exact ⟨0, by simp [geomSeq, h]⟩
    · exact ⟨1, by simp [geomSeq, h]⟩

theorem fib_walks_zero_iff (n : ℕ) : (fibM ^ n) 0 1 = 0 ↔ n = 0 := by
  rw [fib_eq_walks, Nat.cast_eq_zero, Nat.fib_eq_zero]

theorem skolemGraph_fib :
    ∃ (S : Finset ℕ) (P : Finset (ℕ × ℕ)), ∀ k : ℕ,
      (fibM ^ k) 0 1 = 0 ↔ k ∈ S ∨ ∃ q ∈ P, 0 < q.2 ∧ q.1 ≤ k ∧ k % q.2 = q.1 % q.2 := by
  refine ⟨{0}, ∅, fun k => ?_⟩
  rw [fib_walks_zero_iff]
  simp

end ArithGraph
