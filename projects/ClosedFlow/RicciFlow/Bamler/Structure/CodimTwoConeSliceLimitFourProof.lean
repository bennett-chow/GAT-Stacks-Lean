/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeSliceLimit
import RicciFlow.Bamler.Structure.CodimTwoConeFamily
import RicciFlow.Bamler.Structure.CodimTwoConeCharts
import RicciFlow.Bamler.Structure.CodimTwoConeChartMass
import RicciFlow.Bamler.Structure.CodimTwoConeLocalChartsProof
import RicciFlow.Bamler.Structure.CodimTwoConeRadialChartsProof
import RicciFlow.Bamler.Structure.CodimTwoSliceConeLimitAtAgeProof
import RicciFlow.Bamler.Structure.CodimTwoConeSameChartsGlue
import RicciFlow.Bamler.Structure.CodimTwoSingularNullAssembly
import RicciFlow.Bamler.Structure.CodimTwoRadialNullZeroSet
import RicciFlow.Bamler.Structure.CodimTwoRadialSliceLimit
import RicciFlow.Bamler.Structure.CodimTwoSliceGradient
import RicciFlow.Bamler.Structure.HamiltonChartAssembly
import RicciFlow.Bamler.Structure.ChartCoresAssembly
import RicciFlow.Bamler.Structure.AlmostConeSliceEquicontinuityProof
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingCompactness
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingCoordinateBound
import RicciFlow.Bamler.Structure.LimitRowRegularStarClosed
import RicciFlow.Bamler.Structure.RegularPartAlong
import RicciFlow.Bamler.Structure.RegularPartMass
import RicciFlow.Bamler.Structure.RegularPartAlongProof
import RicciFlow.Bamler.Structure.LimitRowSpacetimeSlice
import RicciFlow.Bamler.Structure.LimitRowSpacetimeGlue
import RicciFlow.Bamler.Structure.LimitRowSpacetimeMass

/-! # The cone slice limit of Prop 16.1 at the current frontier, and at `ℝ⁴`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`
(TeX lines 5876–5976), step 2 (the cone limit at a good slice, lines 5915–5935 and
5950–5954), via `Thm_limit_from_almost_cone` (lines 5742–5776) with `k = n - 1`, `Δ = 1`.

`codimTwoConeSliceLimitGen_frontier` composes the existing reductions down to the open,
frozen children below; `codimTwoConeSliceLimitGen_four_frontier` is the instance
`CodimTwoConeSliceLimitStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4` consumed as `hConeLimG`
by `Cor172Chain.lean`. No new child is posited: every hypothesis is an existing frozen
statement with its own "why true" docstring.

**Route.** `codimTwoConeSliceLimitGen_of_open_children`, with

* the cone family from `codimTwoConeFamilyGen_of_children` over the proved chart mass and the
  charts `codimTwoConeChartsGen_of_children ∘ codimTwoConeLocalChartsGen_of_radial ∘
  codimTwoConeRadialChartsGen_of_children`, whose two inputs are the at-age charts
  (`codimTwoConeRadialChartsAtAgeGen_of_children`: regular slice cone data and the cone
  theorem) and the age propagation (`codimTwoConeRadialAgePropagationGen_of_glue`: the glue
  and four transfer children);
* tightness from `codimTwoConeTightnessGen_of_radius_radial`, with the small-radius mass from
  compact capture (`regularPartCompactCapture_of_along`), and the radial null set from the
  radial slice limit (`codimTwoRadialSliceLimit_of_children`: regular slice at age, the proved
  Theorem 15.50 slice compactness, the proved almost-cone slice);
* the proved gradient bound `codimTwoSliceGradientBoundGen`.

The smooth convergence along rows is `limitRowSmoothConvergenceAlong_of_children` over the
space-time core (`limitRowSpacetimeAlong_of_children`: glue and whole sequence, with the
proved mass capture) and the row-to-limit capture.

**Induction cycle.** This is `CSR(n, 2)` material. The route uses `ℛ ⊆ ℛ*` on limit rows only
through `limitRowRegularStar_of_chartKernelNashLocalU`, which is
`limitRowRegularStar_of_lowerBound` applied to Lane C's chart Gaussian (local heat kernel
asymptotics, no splitting regularity), and the proved cover
`limitRowWindowStarSpaceTimeCoverGood` (`Δ = 1`). The open children are Paper II
Theorem 9.31 (glue, whole sequence, capture), the regular slice at an age (`Δ = 1`
working assumption, `canonicalSplittingRegularity_one`), the cone theorem (pure geometry)
and the four same-chart transfers (Theorem 9.31 maps plus Theorem 15.50 at `k = n - 1`).
None consumes `CSR(n, 2)`, Prop 16.1, Cor 16.2 or §15 at `Δ ≥ 2`.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Smooth convergence along limit rows** (Paper II, Theorem 9.31 along the sequence) over
the glue, the whole-sequence child and the row-to-limit capture. -/
theorem limitRowSmoothConvergenceAlong_frontier
    (hG : LimitRowSpacetimeGlueAlongStatement.{u} E)
    (hW : LimitRowSpacetimeWholeSequenceStatement.{u} E)
    (hCap : LimitRowAlongCaptureStatement.{u} E) :
    LimitRowSmoothConvergenceAlongStatement.{u} E :=
  limitRowSmoothConvergenceAlong_of_children
    (limitRowSliceAlong_of_spacetime (limitRowSpacetimeAlong_of_children hG hW)
      limitRowSpacetimeMassCapture)
    hCap

/-- **The cone family (`Thm_limit_from_almost_cone`, lines 5742–5776) at the frontier.** -/
theorem codimTwoConeFamilyGen_frontier {n : ℕ}
    (hG : LimitRowSpacetimeGlueAlongStatement.{u} E)
    (hData : CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n)
    (hCone : SplitRadialConeStructureStatement.{u} n)
    (hCoord : CodimTwoConeSameChartsCoordTransferStatementGen.{u} E n)
    (hRadT : CodimTwoConeSameChartsRadialTransferStatementGen.{u} E n)
    (hMet : CodimTwoConeSameChartsMetricTransferStatementGen.{u} E n)
    (hExh : CodimTwoConeSameChartsExhaustionTransferStatementGen.{u} E n) :
    CodimTwoConeFamilyStatementGen.{u} E n :=
  codimTwoConeFamilyGen_of_children
    (codimTwoConeChartsGen_of_children (codimTwoConeLocalChartsGen_of_radial
      (codimTwoConeRadialChartsGen_of_children
        (codimTwoConeRadialChartsAtAgeGen_of_children hData hCone)
        (codimTwoConeRadialAgePropagationGen_of_glue hG hCoord hRadT hMet hExh))))
    (codimTwoConeChartMassGen n)

/-- **Tightness (`ν^∞_t(𝒮_t) = 0`, line 5894, used at line 5946) at the frontier.** -/
theorem codimTwoConeTightnessGen_frontier [NeZero (Module.finrank ℝ E)] {n : ℕ}
    (hG : LimitRowSpacetimeGlueAlongStatement.{u} E)
    (hW : LimitRowSpacetimeWholeSequenceStatement.{u} E)
    (hCap : LimitRowAlongCaptureStatement.{u} E)
    (hK : ChartKernelNashLocalStatementU.{u})
    (hSlice : CodimTwoRegularSliceAtAgeStatement.{u} E n) :
    CodimTwoConeTightnessStatementGen.{u} E n :=
  have hRad : RegularPartSmallRadiusAtAgeStatement.{u} E n :=
    regularPartSmallRadiusAtAge_of_capture (regularPartCompactCapture_of_along
      (limitRowSmoothConvergenceAlong_frontier hG hW hCap)
      (limitRowRegularStar_of_chartKernelNashLocalU E hK))
  codimTwoConeTightnessGen_of_radius_radial hRad
    (codimTwoRadialNullAtAgeGen_of_sliceLimit hRad
      (codimTwoRadialSliceLimit_of_children hSlice
        (strongSplittingSliceCompactness_of_children
          (strongSplittingSliceCoordinateBound_of_children (parabolicInteriorChartBound E)
            (ricciFlowChartMetricFamilyBound E)))
        (codimTwoAlmostConeSlice_of_equicontinuity
          (almostConeSliceDefectSliceEquicontinuity _))))

/-- **The cone limit at a good slice (lines 5915–5935 and 5950–5954) at the frontier**, in
the model `E` with `finrank E ≠ 0`. -/
theorem codimTwoConeSliceLimitGen_frontier [NeZero (Module.finrank ℝ E)] {n : ℕ}
    (hG : LimitRowSpacetimeGlueAlongStatement.{u} E)
    (hW : LimitRowSpacetimeWholeSequenceStatement.{u} E)
    (hCap : LimitRowAlongCaptureStatement.{u} E)
    (hK : ChartKernelNashLocalStatementU.{u})
    (hSlice : CodimTwoRegularSliceAtAgeStatement.{u} E n)
    (hData : CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n)
    (hCone : SplitRadialConeStructureStatement.{u} n)
    (hCoord : CodimTwoConeSameChartsCoordTransferStatementGen.{u} E n)
    (hRadT : CodimTwoConeSameChartsRadialTransferStatementGen.{u} E n)
    (hMet : CodimTwoConeSameChartsMetricTransferStatementGen.{u} E n)
    (hExh : CodimTwoConeSameChartsExhaustionTransferStatementGen.{u} E n) :
    CodimTwoConeSliceLimitStatementGen.{u} E n :=
  codimTwoConeSliceLimitGen_of_open_children
    (codimTwoConeFamilyGen_frontier hG hData hCone hCoord hRadT hMet hExh)
    (codimTwoConeTightnessGen_frontier hG hW hCap hK hSlice)
    (codimTwoSliceGradientBoundGen n)

/-- `finrank ℝ ℝ⁴ ≠ 0`. -/
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; norm_num⟩

/-- **`hConeLimG` of Cor 17.2: the cone limit at a good slice at `ℝ⁴`, `n = 4`**, over the
eleven open frontier children (see the module docstring). -/
theorem codimTwoConeSliceLimitGen_four_frontier
    (hG : LimitRowSpacetimeGlueAlongStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hW : LimitRowSpacetimeWholeSequenceStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hCap : LimitRowAlongCaptureStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hK : ChartKernelNashLocalStatementU.{0})
    (hSlice : CodimTwoRegularSliceAtAgeStatement.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hData : CodimTwoRegularSliceConeDataAtAgeStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hCone : SplitRadialConeStructureStatement.{0} 4)
    (hCoord : CodimTwoConeSameChartsCoordTransferStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hRadT : CodimTwoConeSameChartsRadialTransferStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hMet : CodimTwoConeSameChartsMetricTransferStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hExh : CodimTwoConeSameChartsExhaustionTransferStatementGen.{0}
      (EuclideanSpace ℝ (Fin 4)) 4) :
    CodimTwoConeSliceLimitStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4 :=
  codimTwoConeSliceLimitGen_frontier hG hW hCap hK hSlice hData hCone hCoord hRadT hMet hExh

end RicciFlow.Bamler.Structure
