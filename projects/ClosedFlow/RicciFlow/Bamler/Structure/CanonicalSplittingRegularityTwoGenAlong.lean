/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CanonicalSplittingRegularityTwoGen
import RicciFlow.Bamler.Structure.LimitRowAlongRouteClosed
import RicciFlow.Bamler.Structure.LimitRowAlongWholeTestsClosed
import RicciFlow.Bamler.Structure.ChartBlowupRescaledEquationAssembly
import RicciFlow.Bamler.Structure.CodimTwoBadRowRegularScaleProved

/-! # `CSR(n, 2)`, `hFlatG` and `hConeLimG` over Lane B's closed Theorem 9.31-along route

Bamler II, Theorem 9.31 along the rows is proved outright (`limitRowSmoothConvergenceAlong`,
with `hG`, `hW`, `hCap` in `LimitRowAlongRouteClosed`). Consequently:
* `hFlatG` (`CodimTwoFlatLimitScalarStatementGen E n`, `2 ≤ n`) is proved, by the 9.31-along
  route `codimTwoFlatLimitScalarGen_of_along_star` with `limitRowRegularStar`;
* `hConeLimG` rests on the slice tail, the cone data and the four same-chart transfers;
* `CanonicalSplittingRegularity n 2` (Bamler III, Corollary 16.2) rests on `hConeLimG` alone.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`hFlatG`, proved** (Theorem 9.31 along the rows, `ℛ ⊆ ℛ*` per row). -/
theorem codimTwoFlatLimitScalarGen_along {n : ℕ} (hn : 2 ≤ n) :
    CodimTwoFlatLimitScalarStatementGen.{u} E n :=
  codimTwoFlatLimitScalarGen_of_along_star hn limitRowSmoothConvergenceAlong
    (limitRowRegularStar _)

/-- **`hConeLimG` over its open C-owned leaves**: the slice tail, the cone data and the four
same-chart transfers. -/
theorem codimTwoConeSliceLimitGen_of_openLeaves [NeZero (Module.finrank ℝ E)] {n : ℕ}
    (hconv : CodimTwoBadRowSliceConvergenceTailStatement.{u} E n)
    (hData : CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n)
    (hCoord : CodimTwoConeSameChartsCoordTransferStatementGen.{u} E n)
    (hRadT : CodimTwoConeSameChartsRadialTransferStatementGen.{u} E n)
    (hMet : CodimTwoConeSameChartsMetricTransferStatementGen.{u} E n)
    (hExh : CodimTwoConeSameChartsExhaustionTransferStatementGen.{u} E n) :
    CodimTwoConeSliceLimitStatementGen.{u} E n :=
  codimTwoConeSliceLimitGen_frontier limitRowSpacetimeGlueAlong limitRowSpacetimeWholeSequence
    limitRowAlongCapture chartKernelNashLocalU (codimTwoRegularSliceAtAge_of_tailOnly hconv)
    hData (splitRadialConeStructure n) hCoord hRadT hMet hExh

/-- **Corollary 16.2 in `ℝⁿ` at `Δ = 2` over `hConeLimG` alone.** -/
theorem canonicalSplittingRegularityTwoGen_of_coneLim {n : ℕ}
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n) :
    CanonicalSplittingRegularity.{u} n 2 :=
  canonicalSplittingRegularityTwoGen_of_leaves limitRowSmoothConvergenceAlong hConeLimG

/-- **Corollary 16.2 in `ℝⁿ` at `Δ = 2` over the open C-owned leaves of `hConeLimG`.** -/
theorem canonicalSplittingRegularityTwoGen_of_coneLeaves {n : ℕ}
    (hconv : CodimTwoBadRowSliceConvergenceTailStatement.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hData : CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hCoord : CodimTwoConeSameChartsCoordTransferStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hRadT : CodimTwoConeSameChartsRadialTransferStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hMet : CodimTwoConeSameChartsMetricTransferStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hExh : CodimTwoConeSameChartsExhaustionTransferStatementGen.{u}
      (EuclideanSpace ℝ (Fin n)) n) :
    CanonicalSplittingRegularity.{u} n 2 := by
  refine canonicalSplittingRegularity_two_of_codimTwo
    ((canonicalCodimTwoRegularityGen_euclidean_iff n).mp ?_)
  rcases le_or_gt n 1 with hn | hn
  · exact canonicalCodimTwoRegularityGen_of_finrank_le_one finrank_euclideanSpace_fin hn
  · have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    exact canonicalCodimTwoRegularityGen_frontier finrank_euclideanSpace_fin
      (codimTwoFlatLimitScalarGen_along (by omega))
      (codimTwoConeSliceLimitGen_of_openLeaves hconv hData hCoord hRadT hMet hExh)
      (codimTwoHalfSpaceDegreeGen n)

end RicciFlow.Bamler.Structure
