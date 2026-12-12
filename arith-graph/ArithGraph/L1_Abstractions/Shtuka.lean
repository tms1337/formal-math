import ArithGraph.L1_Abstractions.Spectral
import Mathlib

/-!
# Shtuka-side abstractions

`HilbertPolya`: a self-adjoint element of a C⋆-algebra whose spectrum parametrizes the
nontrivial zeros of `ζ` via `s = 1/2 + i μ`. Self-adjointness forces `μ` real, hence `StripRH`.

`graphZeta`: the Ihara-style zeta polynomial `det(1 - u A)` of a finite simple graph, as the
reversed characteristic polynomial of its adjacency matrix. Its linear coefficient is
`-trace A = 0`, since a simple graph has no loops.
-/

namespace ArithGraph

/-- The Hilbert–Pólya hypothesis, in C⋆-algebraic form. -/
def HilbertPolya : Prop := ∃ (A : Type) (_ : CStarAlgebra A) (T : A), IsSelfAdjoint T ∧
    ∀ s : ℂ, 0 < s.re → s ≠ 1 → riemannZeta s = 0 → ∃ μ ∈ spectrum ℂ T, s = 1 / 2 + Complex.I * μ

theorem stripRH_of_hilbertPolya : HilbertPolya → StripRH := by
  rintro ⟨A, _, T, hT, h⟩ s hre hs1 hz
  obtain ⟨μ, hμ, rfl⟩ := h s hre hs1 hz
  have hre' : μ = (μ.re : ℂ) := hT.mem_spectrum_eq_re hμ
  have him : μ.im = 0 := by rw [hre']; simp
  simp [Complex.add_re, Complex.mul_re, him]

/-- The graph zeta polynomial `det(1 - u A)`. -/
noncomputable def graphZeta {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Polynomial ℤ :=
  (G.adjMatrix ℤ).charpolyRev

theorem graphZeta_coeff_one {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (graphZeta G).coeff 1 = 0 := by
  rw [graphZeta, Matrix.coeff_charpolyRev_eq_neg_trace, SimpleGraph.trace_adjMatrix]
  simp

end ArithGraph
