/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConvergenceChartScalarProof

/-! # The scalar child of clause (C), closed

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31, journal
9.21) parts (a), (c). `LimitRowAlongCaptureScalarStatement E` from
`limitRowAlongCaptureScalar_of_convergenceChartScalar` and `convergenceChartScalar`
(`ConvergenceChartScalarProof.lean`).
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`LimitRowAlongCaptureScalarStatement E`**, closed. -/
theorem limitRowAlongCaptureScalar : LimitRowAlongCaptureScalarStatement.{u} E :=
  limitRowAlongCaptureScalar_of_convergenceChartScalar convergenceChartScalar.{u, u}

end RicciFlow.Bamler.Structure
