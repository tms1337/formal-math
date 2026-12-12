/-
Copyright (c) 2026. Released under Apache 2.0.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import ShtukaHeight.Negative.NoFiniteFieldHeight

/-!
# Bundled quadratic heights and their elementary laws

A `QuadraticHeight G` bundles a real-valued function on an additive commutative
group obeying the canonical-height scaling law `h (n • g) = n² · h g`.

We record the law for both `ℕ`- and `ℤ`-multiples.  The `ℤ`-law is genuinely
stronger: the `ℕ`-law alone does **not** force `h (-g) = h g`.  (Counterexample
on `G = ℤ`: `h n = n²` for `n ≥ 0`, `h (-n) = 5 n²`; this obeys the `ℕ`-law for
every `g` and `n : ℕ`, yet `h (-1) = 5 ≠ 1 = h 1`, because the `ℕ`-law relates
`h g` only to `h (n • g)` and never links `h g` to `h (-g)`.)  So `map_neg` is
provided via an added `map_zsmul` field; see the module docstring note below.

Elementary laws proved, all gap-free:
* `QuadraticHeight.map_zero` : `h 0 = 0`;
* `QuadraticHeight.map_neg`  : `h (-g) = h g` (uses the `ℤ`-law);
* `QuadraticHeight.vanishes_of_finite` : on a finite group `h` is identically `0`,
  delegating to `finite_quadratic_height_vanishes`.

Non-vacuity: `QuadraticHeight.zeroHeight` builds the zero height on any such
group, and `QuadraticHeight.zmod1` is an explicit `QuadraticHeight (ZMod 1)`.
-/

namespace ShtukaHeight

/-- A **quadratic height** on an additive commutative group `G`: a real-valued
function obeying the canonical-height scaling law `h (n • g) = n² · h g` for
`ℕ`-multiples (`map_nsmul`) and, more strongly, for `ℤ`-multiples (`map_zsmul`).

The `ℤ`-law is not a consequence of the `ℕ`-law (see the module docstring), so it
is carried as a separate field; it is exactly what is needed for `map_neg`. -/
structure QuadraticHeight (G : Type*) [AddCommGroup G] where
  /-- The underlying real-valued height function. -/
  toFun : G → ℝ
  /-- Scaling law for `ℕ`-multiples: `h (n • g) = n² · h g`. -/
  map_nsmul : ∀ (n : ℕ) (g : G), toFun (n • g) = (n : ℝ) ^ 2 * toFun g
  /-- Scaling law for `ℤ`-multiples: `h (n • g) = n² · h g`.  Strictly stronger
  than `map_nsmul`; needed to prove `map_neg`. -/
  map_zsmul : ∀ (n : ℤ) (g : G), toFun (n • g) = (n : ℝ) ^ 2 * toFun g

namespace QuadraticHeight

variable {G : Type*} [AddCommGroup G]

/-- A quadratic height vanishes at the identity: `h 0 = 0`. -/
theorem map_zero (h : QuadraticHeight G) : h.toFun 0 = 0 := by
  simpa using h.map_nsmul 0 0

/-- A quadratic height is even: `h (-g) = h g`.  Derived from the `ℤ`-scaling law
via `(-1) • g = -g` and `((-1 : ℤ) : ℝ) ^ 2 = 1`. -/
theorem map_neg (h : QuadraticHeight G) (g : G) : h.toFun (-g) = h.toFun g := by
  have key := h.map_zsmul (-1) g
  rw [neg_one_zsmul] at key
  simpa using key

/-- On a finite group, every quadratic height is identically zero.  Restates
`finite_quadratic_height_vanishes` for the bundled structure, delegating to it. -/
theorem vanishes_of_finite [Finite G] (h : QuadraticHeight G) :
    ∀ g, h.toFun g = 0 :=
  finite_quadratic_height_vanishes h.toFun h.map_nsmul

/-- The zero height on any additive commutative group; witnesses non-vacuity. -/
def zeroHeight (G : Type*) [AddCommGroup G] : QuadraticHeight G where
  toFun := fun _ => 0
  map_nsmul := by intro n g; simp
  map_zsmul := by intro n g; simp

/-- An explicit `QuadraticHeight (ZMod 1)` (the zero height), so the structure is
inhabited by a concrete term. -/
def zmod1 : QuadraticHeight (ZMod 1) := zeroHeight (ZMod 1)

instance : Inhabited (QuadraticHeight (ZMod 1)) := ⟨zmod1⟩

end QuadraticHeight

end ShtukaHeight
