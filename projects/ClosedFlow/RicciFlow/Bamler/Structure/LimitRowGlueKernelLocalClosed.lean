/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RegularKernelApproxProof

/-! # The local kernel child of the space-time glue, closed

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Theorem 9.21(b) (journal Theorem 9.31), for two
atlas members. `limitRowGlueLocalKernel_of_stage` (`LimitRowGlueKernelLocalUniform.lean`) reduces
`LimitRowGlueLocalKernelStatement` to `LimitRowStageKernelStatement`, which Lane A proves as
`limitRowStageKernel` (`Thm1560RegularKernelApproxProof.lean`): the stage kernel on a window of a
far tail is the row kernel.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

/-- **The local kernel child of the space-time glue**, with no open children. -/
theorem limitRowGlueLocalKernel {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : LimitRowGlueLocalKernelStatement.{u} E :=
  limitRowGlueLocalKernel_of_stage limitRowStageKernel.{u}

end RicciFlow.Bamler.Structure
