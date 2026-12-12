import Mathlib

/-!
# A toy Zilber–Pink / Manin–Mumford instance

Torsion points of `𝔾ₘ²` on the line `x + y = 1`: there are exactly the two points
`(ω, ω̄)` and `(ω̄, ω)` with `ω` a primitive sixth root of unity.
-/

namespace ArithGraph

/-- A complex number is torsion (a root of unity). -/
def IsTorsion (z : ℂ) : Prop := ∃ n : ℕ, 0 < n ∧ z ^ n = 1

/-- Torsion points of `𝔾ₘ²` on the line `x + y = 1`. -/
def SpecialOnLine : Set (ℂ × ℂ) := {p | IsTorsion p.1 ∧ IsTorsion p.2 ∧ p.1 + p.2 = 1}

/-- Lang's theorem for lines in `𝔾ₘ²` (stated as a hypothesis). -/
def LangGm2 : Prop :=
  ∀ a b c : ℂ, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    {p : ℂ × ℂ | IsTorsion p.1 ∧ IsTorsion p.2 ∧ a * p.1 + b * p.2 = c}.Finite

theorem norm_eq_one_of_isTorsion {z : ℂ} : IsTorsion z → ‖z‖ = 1 := by
  rintro ⟨n, hn, h⟩
  exact Complex.norm_eq_one_of_pow_eq_one h (Nat.pos_iff_ne_zero.mp hn)

private lemma re_sq_add_im_sq {z : ℂ} (hz : ‖z‖ = 1) : z.re * z.re + z.im * z.im = 1 := by
  rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz]; norm_num

private lemma re_eq_half {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (h : z + w = 1) :
    z.re = 1 / 2 := by
  have h1 := re_sq_add_im_sq hz
  have h2 := re_sq_add_im_sq hw
  have hre : z.re + w.re = 1 := by simpa using congrArg Complex.re h
  have him : z.im + w.im = 0 := by simpa using congrArg Complex.im h
  have e1 : w.re = 1 - z.re := by linarith
  have e2 : w.im = -z.im := by linarith
  rw [e1, e2] at h2
  nlinarith

theorem specialOnLine_re : ∀ p ∈ SpecialOnLine, p.1.re = 1 / 2 ∧ p.2.re = 1 / 2 := by
  rintro p ⟨h1, h2, h⟩
  have n1 := norm_eq_one_of_isTorsion h1
  have n2 := norm_eq_one_of_isTorsion h2
  exact ⟨re_eq_half n1 n2 h, re_eq_half n2 n1 (by rw [add_comm]; exact h)⟩

theorem specialOnLine_finite : SpecialOnLine.Finite := by
  have hfin : ((fun z : ℂ => (z, 1 - z)) ''
      ({(⟨1 / 2, Real.sqrt 3 / 2⟩ : ℂ), (⟨1 / 2, -(Real.sqrt 3 / 2)⟩ : ℂ)} : Set ℂ)).Finite :=
    (Set.toFinite _).image _
  refine hfin.subset ?_
  intro p hp
  have hre := (specialOnLine_re p hp).1
  obtain ⟨h1, -, hsum⟩ := hp
  have hn := re_sq_add_im_sq (norm_eq_one_of_isTorsion h1)
  rw [hre] at hn
  have h3 : (0 : ℝ) ≤ 3 := by norm_num
  have hprod : (p.1.im - Real.sqrt 3 / 2) * (p.1.im + Real.sqrt 3 / 2) = 0 := by
    nlinarith [Real.sq_sqrt h3]
  refine ⟨p.1, ?_, ?_⟩
  · rcases mul_eq_zero.mp hprod with h | h
    · left
      apply Complex.ext <;> simp [hre]
      linarith
    · right
      apply Complex.ext <;> simp [hre]
      linarith
  · ext
    · rfl
    · show 1 - p.1 = p.2
      rw [← hsum]; ring

private lemma isTorsion_of_sq {ω : ℂ} (h : ω ^ 2 = ω - 1) : IsTorsion ω := by
  have h3 : ω ^ 3 = -1 := by linear_combination (ω + 1) * h
  exact ⟨6, by norm_num, by linear_combination (ω ^ 3 - 1) * h3⟩

theorem omega_mem_specialOnLine :
    ((⟨1 / 2, Real.sqrt 3 / 2⟩ : ℂ), (⟨1 / 2, -(Real.sqrt 3 / 2)⟩ : ℂ)) ∈ SpecialOnLine := by
  have h3 : (0 : ℝ) ≤ 3 := by norm_num
  have hs := Real.sq_sqrt h3
  refine ⟨isTorsion_of_sq ?_, isTorsion_of_sq ?_, ?_⟩
  · apply Complex.ext <;> simp [sq] <;> nlinarith [hs]
  · apply Complex.ext <;> simp [sq] <;> nlinarith [hs]
  · apply Complex.ext <;> norm_num

theorem specialOnLine_finite_of_lang : LangGm2 → SpecialOnLine.Finite := by
  intro hL
  have := hL 1 1 1 one_ne_zero one_ne_zero one_ne_zero
  simp only [one_mul] at this
  exact this

end ArithGraph
