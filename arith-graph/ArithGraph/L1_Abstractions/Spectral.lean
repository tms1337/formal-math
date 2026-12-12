import Mathlib

/-!
# The spectral side: the base graph is Ramanujan

`StripRH`: every zero of `ζ` with positive real part (other than `s = 1`) lies on the line
`Re s = 1/2`. `TrivialCoverRamanujan` is the form in which the ERH statement of the archive
speaks about the trivial cover `F = ℚ`: an entire `Z` that equals `(s - 1) ζ(s)` on `Re s > 1`
and has all its zeros in `Re s > 0` on the line. Both imply `StripRH`; the second through the
identity theorem, since `(s - 1) ζ(s)` is analytic off `s = 1` and the punctured plane is connected.
-/

namespace ArithGraph

open Complex Filter Topology

/-- Zeros of `ζ` in the half-plane `Re s > 0` (off `s = 1`) lie on the critical line. -/
def StripRH : Prop := ∀ s : ℂ, 0 < s.re → s ≠ 1 → riemannZeta s = 0 → s.re = 1 / 2

/-- The trivial cover is Ramanujan, in the shape of the archive's ERH statement for `F = ℚ`. -/
def TrivialCoverRamanujan : Prop := ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
    (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * riemannZeta s) ∧
    (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)

theorem stripRH_of_riemannHypothesis : RiemannHypothesis → StripRH := by
  intro h s hre hs1 hz
  refine h s hz ?_ hs1
  rintro ⟨n, rfl⟩
  have : (-2 * ((n : ℂ) + 1)).re < 0 := by
    simp only [mul_re, neg_re, re_ofNat, add_re, natCast_re, one_re, neg_im, im_ofNat,
      add_im, natCast_im, one_im]
    norm_num
    positivity
  linarith

theorem stripRH_of_trivialCover : TrivialCoverRamanujan → StripRH := by
  rintro ⟨Z, hZ, hagree, hzeros⟩ s hre hs1 hz
  set U : Set ℂ := {1}ᶜ
  have hUo : IsOpen U := isOpen_compl_singleton
  have hUc : IsPreconnected U :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) 1).isPreconnected
  have hg : AnalyticOnNhd ℂ (fun s => (s - 1) * riemannZeta s) U := by
    refine DifferentiableOn.analyticOnNhd ?_ hUo
    intro w hw
    exact ((differentiableAt_id.sub_const 1).mul
      (differentiableAt_riemannZeta hw)).differentiableWithinAt
  have hf : AnalyticOnNhd ℂ Z U := fun w _ => hZ.analyticAt w
  have h2 : (2 : ℂ) ∈ U := by simp [U]
  have hev : Z =ᶠ[𝓝 (2 : ℂ)] fun s => (s - 1) * riemannZeta s := by
    have : {w : ℂ | 1 < w.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [this] with w hw using hagree w hw
  have heq := hf.eqOn_of_preconnected_of_eventuallyEq hg hUc h2 hev
  have : Z s = 0 := by rw [heq (show s ∈ U from hs1)]; simp [hz]
  exact hzeros s hre this

end ArithGraph
