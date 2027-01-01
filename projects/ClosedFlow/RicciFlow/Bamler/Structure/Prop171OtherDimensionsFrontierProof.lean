/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop171OtherDimensionsProof
import RicciFlow.Bamler.Structure.CodimTwoFlatLimitScalarFourProof
import RicciFlow.Bamler.Structure.CodimTwoConeSliceLimitFourProof
import RicciFlow.Bamler.Structure.CodimTwoHalfSpaceDegreeProof

/-! # `hOther`: Proposition 17.1 in the dimensions `n ≥ 2`, `n ≠ 4`, at the Prop 16.1 frontier

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Prop_eps_reg_codim_2` (Proposition 16.1,
line 5862, proof lines 5876–5976), `Prop_reg_codim_4` (Proposition 17.1, line 5984) and the
reduction proof (lines 6011–6044).

`prop171OtherDimensions_frontier` (`Prop171OtherDimensionsProof.lean`) reduces
`Prop171OtherDimensionsStatement` to the three canonical-frame Prop 16.1 children in each
dimension `n ≥ 2`, `n ≠ 4`, and the unit static child `UnitStaticSplitOtherDimensionsStatement`.
This file discharges the three Prop 16.1 children by the dimension-generic routes:

* `CodimTwoHalfSpaceDegreeStatement n` is proved (`codimTwoHalfSpaceDegree`);
* `CodimTwoFlatLimitScalarStatement n` is `codimTwoFlatLimitScalarGen_of_along_star` at `ℝⁿ`
  (any `n ≥ 2`), bridged by `codimTwoFlatLimitScalarStatementGen_euclidean_iff`, with Theorem
  9.31 along the rows from `limitRowSmoothConvergenceAlong_frontier` and `ℛ ⊆ ℛ*` from
  `limitRowRegularStar_of_chartKernelNashLocalU` (that is, `limitRowRegularStar_of_lowerBound`
  over the local chart Gaussian);
* `CodimTwoConeSliceLimitStatement n` is `codimTwoConeSliceLimitGen_frontier` at `ℝⁿ`, bridged
  by `codimTwoConeSliceLimitStatementGen_euclidean_iff`.

The hypotheses of the headline are the existing frozen frontier children of those routes, each
quantified over the dimensions `n ≥ 2`, `n ≠ 4` (exactly the frontier that
`codimTwoConeSliceLimitGen_four_frontier` and `codimTwoFlatLimitScalarFour_of_along_rescaledControl`
use at `ℝ⁴`), and the unit static child. No new child is posited here.

**Cycle check.** No hypothesis mentions `CanonicalSplittingRegularity` at `Δ ≥ 2`, Prop 16.1,
Cor 16.2, Cor 17.2, §15 at `Δ ≥ 2` or the two-split cone-link charts. `ℛ ⊆ ℛ*` enters only
through `limitRowRegularStar_of_lowerBound` (via `limitRowRegularStar_of_chartKernelNashLocalU`).
The `hnash` route of `prop161_frontier` is not used.
-/

set_option autoImplicit false

universe u

namespace RicciFlow.Bamler.Structure

/-- `finrank ℝ ℝⁿ ≠ 0` for `n ≥ 2`. -/
theorem neZero_finrank_euclidean_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; omega⟩

/-- **`hFlat` of `prop171OtherDimensions_frontier`, canonical frame, at `ℝⁿ`, `n ≥ 2`**, over
Theorem 9.31 along the rows (glue, whole sequence, capture) and the local chart Gaussian. -/
theorem codimTwoFlatLimitScalar_euclidean_frontier {n : ℕ} (hn : 2 ≤ n)
    (hG : LimitRowSpacetimeGlueAlongStatement.{u} (EuclideanSpace ℝ (Fin n)))
    (hW : LimitRowSpacetimeWholeSequenceStatement.{u} (EuclideanSpace ℝ (Fin n)))
    (hCap : LimitRowAlongCaptureStatement.{u} (EuclideanSpace ℝ (Fin n)))
    (hK : ChartKernelNashLocalStatementU.{u}) :
    CodimTwoFlatLimitScalarStatement.{u} n :=
  (codimTwoFlatLimitScalarStatementGen_euclidean_iff n).mp
    (codimTwoFlatLimitScalarGen_of_along_star hn
      (limitRowSmoothConvergenceAlong_frontier hG hW hCap)
      (limitRowRegularStar_of_chartKernelNashLocalU _ hK))

/-- **`hConeLim` of `prop171OtherDimensions_frontier`, canonical frame, at `ℝⁿ`, `n ≥ 2`**,
over the frontier children of `codimTwoConeSliceLimitGen_frontier` at `ℝⁿ`. -/
theorem codimTwoConeSliceLimit_euclidean_frontier {n : ℕ} (hn : 2 ≤ n)
    (hG : LimitRowSpacetimeGlueAlongStatement.{u} (EuclideanSpace ℝ (Fin n)))
    (hW : LimitRowSpacetimeWholeSequenceStatement.{u} (EuclideanSpace ℝ (Fin n)))
    (hCap : LimitRowAlongCaptureStatement.{u} (EuclideanSpace ℝ (Fin n)))
    (hK : ChartKernelNashLocalStatementU.{u})
    (hSlice : CodimTwoRegularSliceAtAgeStatement.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hData : CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hCone : SplitRadialConeStructureStatement.{u} n)
    (hCoord : CodimTwoConeSameChartsCoordTransferStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hRadT : CodimTwoConeSameChartsRadialTransferStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hMet : CodimTwoConeSameChartsMetricTransferStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hExh : CodimTwoConeSameChartsExhaustionTransferStatementGen.{u}
      (EuclideanSpace ℝ (Fin n)) n) :
    CodimTwoConeSliceLimitStatement.{u} n :=
  have := neZero_finrank_euclidean_of_two_le hn
  (codimTwoConeSliceLimitStatementGen_euclidean_iff n).mp
    (codimTwoConeSliceLimitGen_frontier hG hW hCap hK hSlice hData hCone hCoord hRadT hMet hExh)

/-- **`hOther`: Proposition 17.1 in the dimensions `n ≥ 2`, `n ≠ 4`**, canonical frame, over
the Prop 16.1 frontier children at `ℝⁿ` (Paper II Theorem 9.31 along rows: `hG`, `hW`, `hCap`;
the local chart Gaussian `hK`; the regular slice and its cone data `hSlice`, `hData`; the cone
theorem `hCone`; the four same-chart transfers) in those dimensions, and the unit static child
`UnitStaticSplitOtherDimensionsStatement` (alternative (ii) of `Prop_reg_codim_4` at `r = 1`).
The half-space degree child is proved. -/
theorem prop171OtherDimensions_of_frontierChildren
    (hG : ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
      LimitRowSpacetimeGlueAlongStatement.{u} (EuclideanSpace ℝ (Fin n)))
    (hW : ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
      LimitRowSpacetimeWholeSequenceStatement.{u} (EuclideanSpace ℝ (Fin n)))
    (hCap : ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
      LimitRowAlongCaptureStatement.{u} (EuclideanSpace ℝ (Fin n)))
    (hK : ChartKernelNashLocalStatementU.{u})
    (hSlice : ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
      CodimTwoRegularSliceAtAgeStatement.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hData : ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
      CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hCone : ∀ n : ℕ, 2 ≤ n → n ≠ 4 → SplitRadialConeStructureStatement.{u} n)
    (hCoord : ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
      CodimTwoConeSameChartsCoordTransferStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hRadT : ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
      CodimTwoConeSameChartsRadialTransferStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hMet : ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
      CodimTwoConeSameChartsMetricTransferStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hExh : ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
      CodimTwoConeSameChartsExhaustionTransferStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hUnit : UnitStaticSplitOtherDimensionsStatement.{u}) :
    Prop171OtherDimensionsStatement.{u} :=
  prop171OtherDimensions_frontier
    (fun n hn h4 => codimTwoFlatLimitScalar_euclidean_frontier hn (hG n hn h4) (hW n hn h4)
      (hCap n hn h4) hK)
    (fun n hn h4 => codimTwoConeSliceLimit_euclidean_frontier hn (hG n hn h4) (hW n hn h4)
      (hCap n hn h4) hK (hSlice n hn h4) (hData n hn h4) (hCone n hn h4) (hCoord n hn h4)
      (hRadT n hn h4) (hMet n hn h4) (hExh n hn h4))
    (fun n _ _ => codimTwoHalfSpaceDegree n) hUnit

end RicciFlow.Bamler.Structure
