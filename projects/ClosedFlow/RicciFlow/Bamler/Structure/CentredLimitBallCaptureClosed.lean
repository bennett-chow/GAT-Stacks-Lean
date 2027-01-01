/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitBallCaptureChildren
import RicciFlow.Bamler.Structure.CentredLimitCylinderCurvatureSmallChildren
import RicciFlow.Bamler.Structure.LimitRowCylinderImageCaptureChildren
import RicciFlow.Bamler.Structure.LimitRowCylinderImageCaptureProof
import RicciFlow.Bamler.Structure.LimitRowWorldlineChartCaptureProof
import RicciFlow.Bamler.Structure.LimitRowFlatImageCurvatureSmallProof

/-! # `CentredLimitBallCaptureStatement` (BallCapture), closed

The frozen adapter child `CentredLimitBallCaptureStatement` (Lane A,
`CentredPastFlatLimitAdapterChildren.lean`, handed to Lane C) holds with no hypotheses:
* 9b `cylinderCurvatureRadiusFloor`;
* 9a `CentredLimitCylinderCurvatureSmallStatement` over
  * 9a-1 `LimitRowCylinderImageCaptureStatement` over 9a-1a `limitRowChartBallCapture` and
    9a-1b `limitRowWorldlineChartCapture`,
  * 9a-2 `limitRowFlatImageCurvatureSmall`.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **9a-1, closed.** -/
theorem limitRowCylinderImageCapture : LimitRowCylinderImageCaptureStatement.{u} E :=
  limitRowCylinderImageCapture_of_children limitRowChartBallCapture limitRowWorldlineChartCapture

/-- **9a, closed.** -/
theorem centredLimitCylinderCurvatureSmall : CentredLimitCylinderCurvatureSmallStatement.{u} E :=
  centredLimitCylinderCurvatureSmall_of_children limitRowCylinderImageCapture
    limitRowFlatImageCurvatureSmall

/-- **BallCapture, closed** (no hypotheses). -/
theorem centredLimitBallCapture : CentredLimitBallCaptureStatement.{u} E :=
  centredLimitBallCapture_of_children centredLimitCylinderCurvatureSmall
    cylinderCurvatureRadiusFloor

end RicciFlow.Bamler.Structure
