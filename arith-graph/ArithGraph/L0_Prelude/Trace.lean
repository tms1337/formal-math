import Mathlib

/-!
# Trace formula for a finite graph

The trace of the `k`-th power of the adjacency matrix counts the closed walks of length `k`.
This is the finite-graph shadow of the explicit formula: a sum over closed walks equals a
sum over the spectrum.
-/

namespace ArithGraph

/-- Number of closed walks of length `k` in `G`. -/
def closedWalks {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : ℕ :=
  ∑ v : V, Fintype.card {p : G.Walk v v // p.length = k}

theorem trace_adjMatrix_pow {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : Matrix.trace (G.adjMatrix ℕ ^ k) = closedWalks G k := by
  rw [Matrix.trace, closedWalks]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.diag_apply, SimpleGraph.adjMatrix_pow_apply_eq_card_walk, Nat.cast_id]
  exact Fintype.card_congr (Equiv.refl _)

end ArithGraph
