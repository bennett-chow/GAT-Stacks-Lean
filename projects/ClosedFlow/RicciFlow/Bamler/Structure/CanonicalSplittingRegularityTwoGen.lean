/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.EpsRegCodimTwo
import RicciFlow.Bamler.Structure.CanonicalSplittingRegularityGeneric
import RicciFlow.Bamler.Structure.Prop161General
import RicciFlow.Bamler.Structure.CodimTwoFrontierGeneric
import RicciFlow.Bamler.Structure.CodimTwoFlatLimitScalarFourProof
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved
import RicciFlow.Bamler.Structure.CodimTwoHalfSpaceDegreeProof
import RicciFlow.Bamler.Structure.CodimTwoConeSliceLimitFourProof
import RicciFlow.Bamler.Structure.SplitRadialConeStructure
import RicciFlow.Bamler.Structure.LimitRowAlongRouteAssembly
import RicciFlow.Bamler.Structure.LimitRowAlongCaptureSubconvergeBridge
import RicciFlow.Bamler.Structure.LimitRowRegularScaleOverPointLimitProved

/-! # The working assumption at `Δ = 2` in every dimension, over its open leaves

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Prop_eps_reg_codim_2` (Proposition 16.1,
TeX l.5862) and its Corollary 16.2 (l.5873), in the canonical model `ℝⁿ`, general `n`.

* `canonicalSplittingRegularityTwoGen_of_leaves`: `CanonicalSplittingRegularity n 2` over
  Theorem 9.31 along the rows (`LimitRowSmoothConvergenceAlongStatement`) and the cone limit at a
  good slice (`CodimTwoConeSliceLimitStatementGen`). The flat-limit scalar step is
  `codimTwoFlatLimitScalarGen_of_along_star` with the unconditional `ℛ ⊆ ℛ*`
  (`limitRowRegularStar`); the half-space degree is proved; `n ≤ 1` is unconditional.
* `canonicalSplittingRegularityTwoGen_of_openLeaves`: the same with the cone limit taken from
  `codimTwoConeSliceLimitGen_frontier` and Theorem 9.31 from
  `limitRowSmoothConvergenceAlong_of_glue_capChildren`. The capture compactness child is
  discharged by `limitRowRegularScaleSubconverge'`, the chart Gaussian and the radial cone
  structure are proved.

Composition only. The Lean route replaces the paper's use of Theorem 15.80 at `(n - 1, 1)`
(l.5915) by `SplitRadialConeStructure` and the `Δ = 1` slice data (coordinator ruling).
-/

set_option autoImplicit false
universe u
namespace RicciFlow.Bamler.Structure

/-- **Cor 16.2 in `ℝⁿ` over Theorem 9.31 along the rows and the cone limit at a good slice.** -/
theorem canonicalSplittingRegularityTwoGen_of_leaves {n : ℕ}
    (hA : LimitRowSmoothConvergenceAlongStatement.{u} (EuclideanSpace ℝ (Fin n)))
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n) :
    CanonicalSplittingRegularity.{u} n 2 := by
  refine canonicalSplittingRegularity_two_of_codimTwo
    ((canonicalCodimTwoRegularityGen_euclidean_iff n).mp ?_)
  rcases le_or_gt n 1 with hn | hn
  · exact canonicalCodimTwoRegularityGen_of_finrank_le_one finrank_euclideanSpace_fin hn
  · exact canonicalCodimTwoRegularityGen_frontier finrank_euclideanSpace_fin
      (codimTwoFlatLimitScalarGen_of_along_star (by omega) hA (limitRowRegularStar _))
      hConeLimG (codimTwoHalfSpaceDegreeGen n)

/-- **Cor 16.2 in `ℝⁿ` over the open leaves of Theorem 9.31 along the rows and of the cone
limit**: the glue, the whole-sequence principle, the capture scalar child, the regular slice and
cone data at age, and the four same-chart transfers. -/
theorem canonicalSplittingRegularityTwoGen_of_openLeaves {n : ℕ}
    (hG : LimitRowSpacetimeGlueAlongStatement.{u} (EuclideanSpace ℝ (Fin n)))
    (hW : LimitRowSpacetimeWholeSequenceStatement.{u} (EuclideanSpace ℝ (Fin n)))
    (hsc : LimitRowAlongCaptureScalarStatement.{u} (EuclideanSpace ℝ (Fin n)))
    (hSlice : CodimTwoRegularSliceAtAgeStatement.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hData : CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hCoord : CodimTwoConeSameChartsCoordTransferStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hRadT : CodimTwoConeSameChartsRadialTransferStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hMet : CodimTwoConeSameChartsMetricTransferStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hExh : CodimTwoConeSameChartsExhaustionTransferStatementGen.{u}
      (EuclideanSpace ℝ (Fin n)) n) :
    CanonicalSplittingRegularity.{u} n 2 := by
  have hsub : LimitRowAlongCaptureSubconvergeStatement.{u} (EuclideanSpace ℝ (Fin n)) :=
    limitRowAlongCaptureSubconverge_of_subconverge' limitRowRegularScaleSubconverge'
  have hA : LimitRowSmoothConvergenceAlongStatement.{u} (EuclideanSpace ℝ (Fin n)) :=
    limitRowSmoothConvergenceAlong_of_glue_capChildren hG hW hsub hsc
  refine canonicalSplittingRegularity_two_of_codimTwo
    ((canonicalCodimTwoRegularityGen_euclidean_iff n).mp ?_)
  rcases le_or_gt n 1 with hn | hn
  · exact canonicalCodimTwoRegularityGen_of_finrank_le_one finrank_euclideanSpace_fin hn
  · have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    exact canonicalCodimTwoRegularityGen_frontier finrank_euclideanSpace_fin
      (codimTwoFlatLimitScalarGen_of_along_star (by omega) hA (limitRowRegularStar _))
      (codimTwoConeSliceLimitGen_frontier hG hW (limitRowAlongCapture_of_children hsub hsc)
        chartKernelNashLocalU hSlice hData (splitRadialConeStructure n) hCoord hRadT hMet hExh)
      (codimTwoHalfSpaceDegreeGen n)

end RicciFlow.Bamler.Structure
