/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastCurvatureDecayGenSplit
import RicciFlow.Bamler.Structure.CentredLimitWindowCoordinateGenProof
import RicciFlow.Bamler.Structure.CentredPoleChartSubconvergeGenProof
import RicciFlow.Bamler.Structure.CentredBaseKernelChartTimeShiftGenProof
import RicciFlow.Bamler.Structure.LimitRowSliceEngineProved

/-! # Child 3 (Gen) of the past curvature decay: the past splitting, over the kernel floor

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7123–7131 (`SYNChangeBaseConv`, `Lem_conv_P_star`, `Thm_limit_from_strong_splitting`).

Target: `CentredLimitPastSplittingStatementGen E n` (`CentredPastCurvatureDecayGenSplit.lean`).
`centredLimitPastSplittingGen_of_kernelFloor` is the line-for-line port of the `n = 4` closure
`centredLimitPastSplitting_of_children limitRowSliceEngine`
(`CentredLimitPastSplittingChildren.lean:256`, `LimitRowSliceEngineProved.lean:40`):

* the slice engine `limitRowSliceEngine` is stated over bare `LimitRow` sequences and is reused
  unchanged on `h.pastLimitRow Y hent` (tolerance limit `h.pastLimitRow_tolerance_tendsto`);
* the split rows at the static point and the base change of a slice convergence are the
  already-ported `CentredSplitRowsGen.pastSplitRow`, `pastSplitRow_split` and `pastBaseSlice`
  (`CentredLimitWindowCoordinateGenProof.lean`);
* the kernel floor is `CentredBaseKernelFloorStatementGen` (D-Gen);
* Theorem 15.50 (`limitFromStrongSplitting`) is applied with `k = n - 2`.

`centredLimitPastSplittingGen_of_sliceIdentification` closes the target over the single open
binder `CentredBaseKernelChartSliceIdentificationStatementGen`, through
`centredBaseKernelFloorGen_of_identification` and the proved time shift
`centredBaseKernelChartTimeShiftGen`.

No `hBoot`, Box210 nullity, `Thm214Nash`, `NoncollapsedRFLimit*`, all-`φ` or all-`Δ` input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child 3 (Gen) over the kernel floor (D-Gen).** Port of
`centredLimitPastSplitting_of_kernelFloor` (`LimitRowSliceEngineProved.lean:40`). -/
theorem centredLimitPastSplittingGen_of_kernelFloor {n : ℕ}
    (hD : CentredBaseKernelFloorStatementGen.{u} E n) :
    CentredLimitPastSplittingStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim c _ t ht ht' hcd
  obtain ⟨-, ⟨Lc⟩⟩ := limitRowSliceEngine Y (h.pastLimitRow Y hent)
    (h.pastLimitRow_tolerance_tendsto Y hent) φ R C hlim c t ht (by linarith)
  have L1 := h.pastBaseSlice Lc
    (hD hdim hn A X y s p B δ D h Y hent φ R C hlim c t ht ht' Lc)
  obtain ⟨ψ, -, yinf, hcl, hgr, hhe, -⟩ := limitFromStrongSplitting (E := E) (k := n - 2)
    (by omega) A (h.pastSplitRow Y hent) (centredPoleCoordsGen B y s p)
    h.tol_tendsto (h.pastSplitRow_split Y hent) φ hlim.1 (t + 1 / 2) (by linarith) c.dim
    c.Carrier (c.metric t) (by omega) L1
  exact ⟨yinf, hcl.1, hgr, hhe⟩

/-- **Child 3 (Gen) over the slice identification binder alone**, the time shift being proved
(`centredBaseKernelChartTimeShiftGen`) and (D-Gen) closed by
`centredBaseKernelFloorGen_of_identification`. -/
theorem centredLimitPastSplittingGen_of_sliceIdentification {n : ℕ}
    (ha : CentredBaseKernelChartSliceIdentificationStatementGen.{u} E n) :
    CentredLimitPastSplittingStatementGen.{u} E n :=
  centredLimitPastSplittingGen_of_kernelFloor
    (centredBaseKernelFloorGen_of_identification ha centredBaseKernelChartTimeShiftGen)

end RicciFlow.Bamler.Structure
