/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoRadialNull
import RicciFlow.Geometry.Manifold.HessianZeroSet

/-! # The Hessian zero-set child of the radial-null step, discharged

`HessianZeroSetNullStatement` is the C1-03 theorem
`riemannianVolumeMeasure_zeroSet_eq_zero_of_hessTensorAt_ne_zero`
(`RicciFlow/Geometry/Manifold/HessianZeroSet.lean`, ported by content from the main
checkout, registered there at 64e46f01d). The radial-null child of the cone tightness step
(Bamler III, arXiv:2009.03243v2, lines 5915–5949) is then open only in Lane B's small-radius
statement and the radial slice limit. Composition only.
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **The Hessian zero-set child, proved** (C1-03). -/
theorem hessianZeroSetNull : HessianZeroSetNullStatement.{u} :=
  fun _ _ _ _ _ _ _ g _ hq hdq hhess =>
    RicciFlow.Geometry.Manifold.riemannianVolumeMeasure_zeroSet_eq_zero_of_hessTensorAt_ne_zero
      g hq hdq hhess

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The radial-null child at age `a`**, over Lane B's small-radius statement and the
radial slice limit. -/
theorem codimTwoRadialNullAtAgeGen_of_sliceLimit {n : ℕ}
    (hRad : RegularPartSmallRadiusAtAgeStatement.{u} E n)
    (hS : CodimTwoRadialSliceLimitStatement.{u} E n) :
    CodimTwoRadialNullAtAgeGen.{u} E n :=
  codimTwoRadialNullAtAgeGen_of_children hRad hS hessianZeroSetNull

end RicciFlow.Bamler.Structure
