/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoWindowCapturePrime
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved

/-! # The capture over glued maps tied to the convergence, with `ℛ ⊆ ℛ*` discharged

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.5815–5816 and Theorem 15.45(c)′.

`limitRowWindowFloorCapture''_of_children` and `codimTwoWindowCapture'_of_floorChildren`
(`CodimTwoWindowCapturePrime.lean`) with the binder `LimitRowRegularStarStatement` (`ℛ ⊆ ℛ*`)
discharged by Lane B's unconditional `limitRowRegularStar` (`LimitRowRegularStarProved.lean`).
The remaining binders are Lane C's `LimitRowRegularScaleSubconvergeStatement'` and
`LimitRowRegularScaleLimitCompactStatement'` and the two children
`LimitRowFloorPointsCloseStatement'` and `LimitRowSpacetimeMapsSliceCaptureStatement`.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The floor capture over glued maps tied to the convergence**, over Lane C's compact capture
and the two children, with `ℛ ⊆ ℛ*` from `limitRowRegularStar`. -/
theorem limitRowWindowFloorCapture''_of_floorChildren
    (hLC : LimitRowRegularScaleLimitCompactStatement'.{u} E)
    (hclose : LimitRowFloorPointsCloseStatement'.{u} E)
    (hslice : LimitRowSpacetimeMapsSliceCaptureStatement.{u} E) :
    LimitRowWindowFloorCaptureStatement''.{u} E :=
  limitRowWindowFloorCapture''_of_children hLC (limitRowRegularStar.{u} E) hclose hslice

/-- **The capture over glued maps tied to the convergence**, over Lane C's subconvergence and
compact capture and the two children, with `ℛ ⊆ ℛ*` from `limitRowRegularStar`. -/
theorem codimTwoWindowCapture'_of_floorChildren_star {n : ℕ}
    (hSub : LimitRowRegularScaleSubconvergeStatement'.{u} E)
    (hLC : LimitRowRegularScaleLimitCompactStatement'.{u} E)
    (hclose : LimitRowFloorPointsCloseStatement'.{u} E)
    (hslice : LimitRowSpacetimeMapsSliceCaptureStatement.{u} E) :
    CodimTwoWindowCaptureStatementGen'.{u} E n :=
  codimTwoWindowCapture'_of_floorChildren hSub hLC (limitRowRegularStar.{u} E) hclose hslice

end RicciFlow.Bamler.Structure
