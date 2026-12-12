/-
Copyright (c) 2026. Released under Apache 2.0.
-/
import Mathlib.NumberTheory.FLT.MasonStothers

/-!
# Shadow 1 (function-field abc), unconditional

The integer abc conjecture is open (recorded as `Conjecture.AbcConjecture`).  Its
function-field analogue — the Mason–Stothers theorem — is a *theorem*, already in
Mathlib as `Polynomial.abc`.  This module records the simplest shadow as a
genuine, unconditional result in the degree/radical form:

  for coprime `a b c` over a field with `a + b + c = 0` and not all derivatives
  zero, each term's degree is strictly less than `deg (radical (a*b*c))`.

All results are gap-free `theorem`s (axioms = the standard three); the hypothesis
bundle is satisfiable (`polynomial_abc_sat`), so nothing here is vacuous.
-/

namespace ShtukaHeight.Shadows

open Polynomial UniqueFactorizationMonoid

variable {k : Type*} [Field k] [DecidableEq k]

/-- **Function-field abc, max form.**  Under the non-constant hypothesis, every
term's degree is `< deg (radical (a*b*c))`.  Immediate from `Polynomial.abc`:
the alternative branch (all derivatives zero) is excluded by `hderiv`. -/
theorem polynomial_abc_maxDeg {a b c : k[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (hsum : a + b + c = 0)
    (hderiv : ¬ (derivative a = 0 ∧ derivative b = 0 ∧ derivative c = 0)) :
    a.natDegree < (radical (a * b * c)).natDegree ∧
    b.natDegree < (radical (a * b * c)).natDegree ∧
    c.natDegree < (radical (a * b * c)).natDegree := by
  rcases Polynomial.abc ha hb hc hab hsum with ⟨h1, h2, h3⟩ | hd
  · exact ⟨h1, h2, h3⟩
  · exact absurd hd hderiv

/-- **Function-field abc (headline, simplest shadow).**  The degree of `c` is
strictly less than the degree of the radical of `a*b*c` — the function-field
analogue of `log c < (1+ε) log rad` with the sharp `ε = 0` and `+1`. -/
theorem polynomial_abc_degree_c {a b c : k[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (hsum : a + b + c = 0)
    (hderiv : ¬ (derivative a = 0 ∧ derivative b = 0 ∧ derivative c = 0)) :
    c.natDegree < (radical (a * b * c)).natDegree :=
  (polynomial_abc_maxDeg ha hb hc hab hsum hderiv).2.2

/-- The hypothesis bundle is satisfiable over `ℚ[X]`: take `a = X`, `b = 1`,
`c = -(X+1)`.  (Witness that `polynomial_abc_degree_c` is not vacuous.) -/
theorem polynomial_abc_sat :
    ∃ (a b c : ℚ[X]), a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ IsCoprime a b ∧
      a + b + c = 0 ∧ ¬ (derivative a = 0 ∧ derivative b = 0 ∧ derivative c = 0) := by
  have hXadd : (X + 1 : ℚ[X]) ≠ 0 := by simpa using (monic_X_add_C (1 : ℚ)).ne_zero
  refine ⟨X, 1, -(X + 1), X_ne_zero, one_ne_zero, neg_ne_zero.mpr hXadd,
    isCoprime_one_right, by ring, ?_⟩
  rintro ⟨h, -, -⟩
  rw [derivative_X] at h
  exact one_ne_zero h

end ShtukaHeight.Shadows

#print axioms ShtukaHeight.Shadows.polynomial_abc_maxDeg
#print axioms ShtukaHeight.Shadows.polynomial_abc_degree_c
#print axioms ShtukaHeight.Shadows.polynomial_abc_sat
