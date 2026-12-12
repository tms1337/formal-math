import ArithGraph.L0_Prelude.Trace
/-! Frozen red test for node `Trace`. -/
open ArithGraph SimpleGraph

#print axioms ArithGraph.trace_adjMatrix_pow

-- contract: definition and statement
example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    closedWalks G k = ∑ v : V, Fintype.card {p : G.Walk v v // p.length = k} := rfl
example : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    Matrix.trace (G.adjMatrix ℕ ^ k) = closedWalks G k := @trace_adjMatrix_pow

-- NONVAC: the statement applies to a concrete graph
example : Matrix.trace ((completeGraph (Fin 3)).adjMatrix ℕ ^ 2) = closedWalks (completeGraph (Fin 3)) 2 :=
  trace_adjMatrix_pow _ 2

-- WITNESS: K3 has 6 closed walks of length 2 (one out-and-back per ordered edge)
example : closedWalks (completeGraph (Fin 3)) 2 = 6 := by
  rw [← trace_adjMatrix_pow]
  decide
