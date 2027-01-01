/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RicciFlowHeatHessianEnergyProof
import RicciFlow.Bamler.Structure.HeatKernelDuhamelL1Proof
import RicciFlow.Bamler.Structure.RicciFlowHeatHessianBochnerProof

/-! # The Hessian defect of a heat flow under Ricci flow, closed

Bamler III, arXiv:2009.03243v2, Theorem 15.50, proof (TeX lines 5367–5378). The KWT child
`RicciFlowHeatHessianDefectStatement` (`Thm1550KernelWeakTranslationChildren.lean`) follows from
`ricciFlowHeatHessianDefect_of_duhamel_bochner` and the two proved children
`heatKernelDuhamelL1` and `ricciFlowHeatHessianBochner`.
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`RicciFlowHeatHessianDefectStatement` holds.** -/
theorem ricciFlowHeatHessianDefect : RicciFlowHeatHessianDefectStatement.{u} E :=
  ricciFlowHeatHessianDefect_of_duhamel_bochner heatKernelDuhamelL1 ricciFlowHeatHessianBochner

end RicciFlow.Bamler.Structure
