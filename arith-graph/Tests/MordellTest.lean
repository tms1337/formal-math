import ArithGraph.L3_Instances.Mordell
/-! Frozen red test for node `Mordell`. -/
open ArithGraph

#print axioms ArithGraph.finite_of_mordellGraphFor
#print axioms ArithGraph.fermat_quartic_points
#print axioms ArithGraph.mordell_fermat_quartic
#print axioms ArithGraph.mordell_line_false

-- contract
example (C : ℚ → ℚ → Prop) : MordellGraphFor C = ∃ B : ℝ, ∀ x y : ℚ, C x y → ht x ≤ B ∧ ht y ≤ B := rfl
example : ∀ C : ℚ → ℚ → Prop, MordellGraphFor C → {p : ℚ × ℚ | C p.1 p.2}.Finite := finite_of_mordellGraphFor
example : ∀ x y : ℚ, x ^ 4 + y ^ 4 = 1 → x = 0 ∨ y = 0 := fermat_quartic_points
example : MordellGraphFor (fun x y : ℚ => x ^ 4 + y ^ 4 = 1) := mordell_fermat_quartic
example : ¬ MordellGraphFor (fun x y : ℚ => x + y = 1) := mordell_line_false

-- NONVAC: the quartic has a rational point
example : (1 : ℚ) ^ 4 + 0 ^ 4 = 1 := by norm_num
-- WITNESS: so its rational points form a finite set
example : {p : ℚ × ℚ | p.1 ^ 4 + p.2 ^ 4 = 1}.Finite :=
  finite_of_mordellGraphFor _ mordell_fermat_quartic
-- FALSIFIER: the genus-0 line has no ball (mordell_line_false above)
