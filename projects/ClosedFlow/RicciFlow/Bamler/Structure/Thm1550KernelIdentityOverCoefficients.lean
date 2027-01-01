/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550RowSliceTransferProof
import RicciFlow.Bamler.Structure.Thm1550KernelPointwiseOfDoubleWeakProof
import RicciFlow.Bamler.Structure.Thm1550RowDoubleWeakTieProof
import RicciFlow.Bamler.Structure.RicciFlowHeatHessianDefectClosed
import RicciFlow.Bamler.Structure.RegularPartKernelLeftGradientRegularityProof
import RicciFlow.Bamler.Structure.ParallelFieldIntegrationByPartsProof

/-! # Theorem 15.50 (iv) over the two coefficient children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331), proof, TeX lines 5352–5383.
Every node of the KWT and kernel-identity trees is proved except the two row coefficient
children `Thm1550RowSliceGradientConvergenceStatement` and
`Thm1550RowSliceLaplacianConvergenceStatement` (`Thm1550RowSliceTransferProof.lean`):

* `thm1550RowTransplantConvergence_of_coefficients`: `Thm1550RowTransplantConvergenceStatement`;
* `thm1550KernelWeakTranslation_of_coefficients`: `Thm1550KernelWeakTranslationStatement`, with
  the proved siblings `thm1550KernelPointwiseOfDoubleWeak`, `thm1550RowDoubleWeakTie`,
  `ricciFlowHeatHessianDefect` and `thm1550RowTransplantRegularity`;
* `thm1550KernelIdentity_of_coefficients`: `Thm1550KernelIdentityStatement`, with
  `regularPartKernelLeftGradientRegularity` and `parallelFieldIntegrationByParts`.
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`Thm1550RowTransplantConvergenceStatement` over the two coefficient children.** -/
theorem thm1550RowTransplantConvergence_of_coefficients {k : ℕ}
    (hG : Thm1550RowSliceGradientConvergenceStatement.{u} E k)
    (hL : Thm1550RowSliceLaplacianConvergenceStatement.{u} E k) :
    Thm1550RowTransplantConvergenceStatement.{u} E k :=
  thm1550RowTransplantConvergence_of_sliceTransfer (thm1550RowSliceTransfer_of_children hG hL)

/-- **`Thm1550KernelWeakTranslationStatement` over the two coefficient children.** -/
theorem thm1550KernelWeakTranslation_of_coefficients {k : ℕ}
    (hG : Thm1550RowSliceGradientConvergenceStatement.{u} E k)
    (hL : Thm1550RowSliceLaplacianConvergenceStatement.{u} E k) :
    Thm1550KernelWeakTranslationStatement.{u} E k :=
  thm1550KernelWeakTranslation_of_children thm1550KernelPointwiseOfDoubleWeak
    thm1550RowDoubleWeakTie ricciFlowHeatHessianDefect thm1550RowTransplantRegularity
    (thm1550RowTransplantConvergence_of_coefficients hG hL)

/-- **`Thm1550KernelIdentityStatement` over the two coefficient children.** -/
theorem thm1550KernelIdentity_of_coefficients {k : ℕ}
    (hG : Thm1550RowSliceGradientConvergenceStatement.{u} E k)
    (hL : Thm1550RowSliceLaplacianConvergenceStatement.{u} E k) :
    Thm1550KernelIdentityStatement.{u} E k :=
  thm1550KernelIdentity_of_children (thm1550KernelWeakTranslation_of_coefficients hG hL)
    regularPartKernelLeftGradientRegularity parallelFieldIntegrationByParts

end RicciFlow.Bamler.Structure
