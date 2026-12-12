/-
Copyright (c) 2026. Released under Apache 2.0.

Single-global-section upgrade of the product-formula bridge.

The abstract `ProductFormulaData` (see `ProductFormula.lean`) carried the bridge
`pos = neg` as a bare assumed field. That hid the one real insight of the
Vojta/NDD picture: `pos` and `neg` must be the archimedean and non-archimedean
parts of ONE global object, and then `pos = neg` is forced by the product
formula — it is NOT an independent assumption, and it carries NO abc-strength.

`AdelicData` models one global section by its local log-norms `val v` over a
finite set of places, with the ARCHIMEDEAN places marked by `arch` and the
product formula as the single field `pf : ∑ v, val v = 0`. The bridge
`pos_eq_neg` is then a THEOREM. `ProductFormulaData.ofAdelic` rebuilds the
abstract datum with its `hpf` field filled by that theorem, so the height chain
now rests on the product formula, not on an assumed equality. The two genuine
inputs — the archimedean lower bound and the non-archimedean/radical upper
bound — remain explicit hypotheses; the abc-strength still lives only in the
latter.
-/
import Mathlib
import ShtukaHeight.Reductions.ProductFormula

namespace ShtukaHeight.Reductions

open Finset

/-- Local log-norms `val v = log ‖Φ‖_v` of one global section `Φ` over a finite
set of places `ι`, with `arch` the archimedean places and `pf` the product
formula `∑_v val v = 0`. The product formula is the ONE modeling input. -/
structure AdelicData (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- local log-norm at each place -/
  val : ι → ℝ
  /-- the archimedean places -/
  arch : Finset ι
  /-- product formula: the global log-norms sum to zero -/
  pf : ∑ v, val v = 0

namespace AdelicData

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : AdelicData ι)

/-- Archimedean contribution `pos = ∑_{v | ∞} log ‖Φ‖_v`. -/
def pos : ℝ := ∑ v ∈ D.arch, D.val v

/-- Non-archimedean contribution `neg = -∑_{v ∤ ∞} log ‖Φ‖_v`. -/
def neg : ℝ := -∑ v ∈ D.archᶜ, D.val v

/-- The product-formula bridge `pos = neg`, DERIVED from `pf`.
This is the whole mathematical content the product formula contributes:
it carries no abc-strength, only the exact equality of the two sides. -/
theorem pos_eq_neg : D.pos = D.neg := by
  have h : (∑ v ∈ D.arch, D.val v) + (∑ v ∈ D.archᶜ, D.val v) = 0 := by
    rw [Finset.sum_add_sum_compl]; exact D.pf
  unfold pos neg
  linarith

end AdelicData

/-- Build the abstract `ProductFormulaData` from a single global section: the
bridge field `hpf` is supplied by the derived `pos_eq_neg`, so chaining now
rests on the product formula, not on an assumed equality. `harch`/`hfin` remain
the inputs a real proof must still supply. -/
def ProductFormulaData.ofAdelic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : AdelicData ι) (logc lograd ε C : ℝ)
    (harch : logc ≤ D.pos) (hfin : D.neg ≤ (1 + ε) * lograd + C) :
    ProductFormulaData where
  logc := logc
  lograd := lograd
  ε := ε
  C := C
  pos := D.pos
  neg := D.neg
  hpf := D.pos_eq_neg
  harch := harch
  hfin := hfin

/-- Height bound from a single global section: given the product formula (inside
`D`), an archimedean lower bound and a non-archimedean upper bound, the Weil
height `logc` satisfies `logc ≤ (1+ε)·lograd + C`. The bridge is no longer
assumed; only `harch` and `hfin` are. -/
theorem logc_le_of_adelic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : AdelicData ι) (logc lograd ε C : ℝ)
    (harch : logc ≤ D.pos) (hfin : D.neg ≤ (1 + ε) * lograd + C) :
    logc ≤ (1 + ε) * lograd + C :=
  logc_le_of_productFormula (ProductFormulaData.ofAdelic D logc lograd ε C harch hfin)

/-- A concrete two-place section witnessing non-vacuity: `val = (1, -1)`, one
archimedean place, product formula `1 + (-1) = 0`. -/
def exAdelic : AdelicData (Fin 2) where
  val := ![1, -1]
  arch := {0}
  pf := by simp [Fin.sum_univ_two]

theorem exAdelic_pos_eq_one : exAdelic.pos = 1 := by
  simp [AdelicData.pos, exAdelic, Finset.sum_singleton]

/-- The witness bridge equates two NONZERO quantities (`pos = neg = 1 ≠ 0`), so
`pos_eq_neg` is not the vacuous `0 = 0`. -/
theorem exAdelic_nonvacuous : exAdelic.pos = exAdelic.neg ∧ exAdelic.pos ≠ 0 :=
  ⟨exAdelic.pos_eq_neg, by rw [exAdelic_pos_eq_one]; norm_num⟩

end ShtukaHeight.Reductions
