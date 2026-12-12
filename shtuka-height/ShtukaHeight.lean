/-
Copyright (c) 2026. Released under Apache 2.0.
-/
-- Root of the library.  Proven theorems live in Core/, Engine/ and Negative/;
-- open statements are recorded as `def : Prop` in Conjecture/.
import ShtukaHeight.Core.ConditionalBound
import ShtukaHeight.Core.QuadraticHeight
import ShtukaHeight.Core.Delta
import ShtukaHeight.Engine.Slope
import ShtukaHeight.Engine.HNPolygon
import ShtukaHeight.Engine.Semistable
import ShtukaHeight.Negative.NoFiniteFieldHeight
import ShtukaHeight.Conjecture.Statements
import ShtukaHeight.Conjecture.Radical

import ShtukaHeight.Shadows.PolynomialAbc

import ShtukaHeight.Reductions.AbcFromH
import ShtukaHeight.Reductions.ProductFormula
import ShtukaHeight.Reductions.ProductFormulaObject
import ShtukaHeight.Reductions.HeightPipeline

import ShtukaHeight.Shadows.AbcSquarefree
import ShtukaHeight.Shadows.AbcConsequences
import ShtukaHeight.Shadows.PowerfulSplit
import ShtukaHeight.Shadows.AbcBoundary
import ShtukaHeight.Shadows.QualityBank
import ShtukaHeight.Shadows.AbcCounting
import ShtukaHeight.Reductions.IntegerAdelic
import ShtukaHeight.Reductions.WeilEncoding
import ShtukaHeight.Shadows.FreySzpiro
import ShtukaHeight.Shadows.TwoSided
import ShtukaHeight.Shadows.AbcAlmostAll
import ShtukaHeight.Shadows.AbcAlmostAllMono
import ShtukaHeight.Shadows.CubeFree
import ShtukaHeight.Shadows.IntegerWronskian
