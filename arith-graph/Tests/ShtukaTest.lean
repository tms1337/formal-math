import ArithGraph.L1_Abstractions.Shtuka
/-! Frozen red test for node `Shtuka`. -/
open ArithGraph

#print axioms ArithGraph.stripRH_of_hilbertPolya
#print axioms ArithGraph.graphZeta_coeff_one

-- contract
example : HilbertPolya = ∃ (A : Type) (_ : CStarAlgebra A) (T : A), IsSelfAdjoint T ∧
    ∀ s : ℂ, 0 < s.re → s ≠ 1 → riemannZeta s = 0 → ∃ μ ∈ spectrum ℂ T, s = 1 / 2 + Complex.I * μ := rfl
example : HilbertPolya → StripRH := stripRH_of_hilbertPolya
example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphZeta G = (G.adjMatrix ℤ).charpolyRev := rfl
example : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (graphZeta G).coeff 1 = 0 := @graphZeta_coeff_one

-- NONVAC: a concrete graph
example : (graphZeta (SimpleGraph.completeGraph (Fin 3))).coeff 1 = 0 := graphZeta_coeff_one _
-- WITNESS: the constant term of det(1 - uA) is 1
example : (graphZeta (SimpleGraph.completeGraph (Fin 3))).coeff 0 = 1 := by
  rw [graphZeta, Polynomial.coeff_zero_eq_eval_zero, Matrix.charpolyRev, ← Polynomial.coe_evalRingHom,
    RingHom.map_det]
  have : (RingHom.mapMatrix (Polynomial.evalRingHom (0:ℤ)))
      (1 - (Polynomial.X : Polynomial ℤ) • ((SimpleGraph.completeGraph (Fin 3)).adjMatrix ℤ).map Polynomial.C) = 1 := by
    ext i j
    simp [Matrix.one_apply]; split_ifs <;> simp
  rw [this, Matrix.det_one]
