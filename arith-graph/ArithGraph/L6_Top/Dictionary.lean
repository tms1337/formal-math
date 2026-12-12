import ArithGraph.L4_Routes.AbcGraph
import ArithGraph.L1_Abstractions.Proximity
import ArithGraph.L1_Abstractions.Spectral
import ArithGraph.L0_Prelude.Trace
import ArithGraph.L0_Prelude.FibWalk

/-!
# The dictionary

Every proved bridge between the graph world and the classical statements, in one theorem.
None of these proves one of the nine results; they say that the graph forms mean exactly
(or at least) what the classical forms mean.
-/

namespace ArithGraph

theorem dictionary : (∀ {n : ℕ}, n ≠ 0 → walkLen n = Real.log n) ∧
    (∀ n : ℕ, support n ≤ walkLen n) ∧
    (AbcGraph ↔ AbcClassical) ∧
    (AbcTowerForm → AbcGraph) ∧
    (∀ {α x y r : ℝ}, 1 < y → α ≠ x → (prox α x < r * Real.log y ↔ y ^ (-r) < |α - x|)) ∧
    (RiemannHypothesis → StripRH) ∧
    (TrivialCoverRamanujan → StripRH) ∧
    (∀ n : ℕ, (fibM ^ n) 0 1 = (Nat.fib n : ℤ)) :=
  ⟨walkLen_eq_log, support_le_walkLen, abcGraph_iff_classical, abcGraph_of_towerForm,
    prox_lt_iff, stripRH_of_riemannHypothesis, stripRH_of_trivialCover, fib_eq_walks⟩

end ArithGraph
