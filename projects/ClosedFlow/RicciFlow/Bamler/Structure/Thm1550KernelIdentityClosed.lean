/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550KernelIdentityOverCoefficients
import RicciFlow.Bamler.Structure.Thm1550RowSliceChartRowGradientProof
import RicciFlow.Bamler.Structure.Thm1550RowSliceChartEuclidLaplacianProof

/-! # Theorem 15.50, conclusion (2): the kernel identity, closed

Bamler III, arXiv:2009.03243v2, Theorem 15.50. Both chart-local coefficient children are now
proved (`thm1550RowSliceGradientChartLocal`, `thm1550RowSliceLaplacianChartLocal`), so the two
coefficient convergences, the slice transfer, the transplant convergence and
`Thm1550KernelIdentityStatement` hold with no hypotheses. -/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`Thm1550RowSliceLaplacianConvergenceStatement`, proved.** -/
theorem thm1550RowSliceLaplacianConvergence {k : ℕ} :
    Thm1550RowSliceLaplacianConvergenceStatement.{u} E k :=
  thm1550RowSliceLaplacianConvergence_of_children thm1550RowSliceLaplacianChartLocal

/-- **`Thm1550RowSliceTransferStatement`, proved.** -/
theorem thm1550RowSliceTransfer {k : ℕ} : Thm1550RowSliceTransferStatement.{u} E k :=
  thm1550RowSliceTransfer_of_chartLocal thm1550RowSliceGradientChartLocal
    thm1550RowSliceLaplacianChartLocal

/-- **`Thm1550RowTransplantConvergenceStatement`, proved.** -/
theorem thm1550RowTransplantConvergence {k : ℕ} :
    Thm1550RowTransplantConvergenceStatement.{u} E k :=
  thm1550RowTransplantConvergence_of_coefficients thm1550RowSliceGradientConvergence
    thm1550RowSliceLaplacianConvergence

/-- **Theorem 15.50 (2), `Thm1550KernelIdentityStatement`, proved.** -/
theorem thm1550KernelIdentity {k : ℕ} : Thm1550KernelIdentityStatement.{u} E k :=
  thm1550KernelIdentity_of_coefficients thm1550RowSliceGradientConvergence
    thm1550RowSliceLaplacianConvergence

end RicciFlow.Bamler.Structure
