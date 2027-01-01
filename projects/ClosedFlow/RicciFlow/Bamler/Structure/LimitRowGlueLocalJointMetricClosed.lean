/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConvergenceChartJointFormProof

/-! # Joint metric convergence of the local maps of an atlas member, closed

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31, journal
9.21(a), metric line in space-time). `LimitRowGlueLocalJointMetricStatement E` from
`limitRowGlueLocalJointMetric_of_children` and its two chart children,
`convergenceChartJointForm` (`ConvergenceChartJointFormProof.lean`) and
`convergenceChartJointFormSmooth` (`ConvergenceChartJointFormSmoothProof.lean`).
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`LimitRowGlueLocalJointMetricStatement E`**, closed. -/
theorem limitRowGlueLocalJointMetric : LimitRowGlueLocalJointMetricStatement.{u} E :=
  limitRowGlueLocalJointMetric_of_children convergenceChartJointForm.{u, u}
    convergenceChartJointFormSmooth.{u, u}

end RicciFlow.Bamler.Structure
