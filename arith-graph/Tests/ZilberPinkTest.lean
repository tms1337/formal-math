import ArithGraph.L3_Instances.ZilberPink
/-! Frozen red test for node `ZilberPink`. -/
open ArithGraph

#print axioms ArithGraph.norm_eq_one_of_isTorsion
#print axioms ArithGraph.specialOnLine_re
#print axioms ArithGraph.specialOnLine_finite
#print axioms ArithGraph.omega_mem_specialOnLine
#print axioms ArithGraph.specialOnLine_finite_of_lang

-- contract
example (z : ℂ) : IsTorsion z = ∃ n : ℕ, 0 < n ∧ z ^ n = 1 := rfl
example : SpecialOnLine = {p : ℂ × ℂ | IsTorsion p.1 ∧ IsTorsion p.2 ∧ p.1 + p.2 = 1} := rfl
example : LangGm2 = ∀ a b c : ℂ, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    {p : ℂ × ℂ | IsTorsion p.1 ∧ IsTorsion p.2 ∧ a * p.1 + b * p.2 = c}.Finite := rfl
example : ∀ {z : ℂ}, IsTorsion z → ‖z‖ = 1 := @norm_eq_one_of_isTorsion
example : ∀ p ∈ SpecialOnLine, p.1.re = 1 / 2 ∧ p.2.re = 1 / 2 := specialOnLine_re
example : SpecialOnLine.Finite := specialOnLine_finite
example : LangGm2 → SpecialOnLine.Finite := specialOnLine_finite_of_lang

-- NONVAC: the special set is nonempty (sixth roots of unity)
example : ((⟨1 / 2, Real.sqrt 3 / 2⟩ : ℂ), (⟨1 / 2, -(Real.sqrt 3 / 2)⟩ : ℂ)) ∈ SpecialOnLine :=
  omega_mem_specialOnLine
-- WITNESS: the two coordinates of that point add to 1
example : (⟨1 / 2, Real.sqrt 3 / 2⟩ : ℂ) + ⟨1 / 2, -(Real.sqrt 3 / 2)⟩ = 1 := by
  apply Complex.ext <;> simp <;> norm_num
