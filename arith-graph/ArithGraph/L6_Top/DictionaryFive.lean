import ArithGraph.L3_Instances.Mordell
import ArithGraph.L4_Routes.Vojta
import ArithGraph.L3_Instances.ZilberPink
import ArithGraph.L1_Abstractions.Shtuka
import ArithGraph.L3_Instances.Skolem

/-!
# The dictionary, second part: the five added facts

Every proved bridge for Mordell, Vojta, Zilber–Pink, absolute shtuki and Skolem, in one
theorem. Each is an instance, an equivalence or an implication; none proves the general result.
-/

namespace ArithGraph

theorem dictionary_five : (∀ B : ℝ, {q : ℚ | ht q ≤ B}.Finite) ∧
    MordellGraphFor (fun x y : ℚ => x ^ 4 + y ^ 4 = 1) ∧
    ¬ MordellGraphFor (fun x y : ℚ => x + y = 1) ∧
    (VojtaP1 ↔ AbcGraph) ∧
    SpecialOnLine.Finite ∧
    (HilbertPolya → StripRH) ∧
    (∀ c u0 : ℤ, (∃ k, geomSeq c u0 k = 0) ↔ (u0 = 0 ∨ c = 0)) :=
  ⟨finite_ball, mordell_fermat_quartic, mordell_line_false, vojtaP1_iff_abcGraph,
    specialOnLine_finite, stripRH_of_hilbertPolya, skolem_order_one⟩

end ArithGraph
