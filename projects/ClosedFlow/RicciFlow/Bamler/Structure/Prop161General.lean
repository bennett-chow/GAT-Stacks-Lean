/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoFrontierGeneric
import RicciFlow.Bamler.Structure.CodimTwoHalfSpaceDegreeProof
import RicciFlow.Bamler.Structure.CodimTwoSingularNullAssembly
import RicciFlow.Bamler.Structure.CodimTwoConeCharts
import RicciFlow.Bamler.Structure.CodimTwoConeChartMass
import RicciFlow.Bamler.Structure.CodimTwoSliceGradient
import RicciFlow.Bamler.Structure.CodimTwoRadialNullZeroSet
import RicciFlow.Bamler.Structure.CodimTwoRadialSliceLimit
import RicciFlow.Bamler.Structure.CodimTwoAlmostConeSlice
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingRevised
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingFrontier
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingFlat
import RicciFlow.Bamler.Structure.RegularPartEngineRevised
import RicciFlow.Bamler.Structure.RegularPartAlong
import RicciFlow.Bamler.Structure.RegularPartAlongProof
import RicciFlow.Bamler.Structure.LimitRowSpacetimeSlice
import RicciFlow.Bamler.Structure.LimitRowRegularStarAssembly
import RicciFlow.Bamler.Structure.LimitRowWindowRowChart
import RicciFlow.Bamler.Structure.LimitRowChartTimesNhd
import RicciFlow.Bamler.Structure.Prop173WorkingAssumptionTwo
import RicciFlow.Bamler.Structure.ClosedPastThreeSplitRegularityNoExtension
import RicciFlow.Bamler.Structure.EpsRegCodimTwo
import RicciFlow.Bamler.Regularity.LowDimensionalRadius
import RicciFlow.Analysis.Heat.ParabolicInteriorChartChildren

/-! # Proposition 16.1 and Corollary 16.2 in every dimension, current frontier

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, §16: `Prop_eps_reg_codim_2` (TeX line
5862), its proof (lines 5876–5976), and the Corollary after it (line 5873).

**Frozen statements (reused, not duplicated).** The existing statements are already stated in
every dimension `n`; only their frontier compositions were specialised to `n = 4`.

* Prop 16.1: `CanonicalCodimTwoRegularityGen E n` (model `E` with `finrank E = n`),
  `CanonicalCodimTwoRegularity n` (model `ℝⁿ`), and `EpsRegCodimTwoDomainStatement E` (closed
  unit sources, every `ε ∈ (0, ε₀]`, splitting dimension `finrank E - 1`).
* Cor 16.2: `WorkingAssumptionStatement E 2` and `CanonicalSplittingRegularity n 2`.

**Low dimensions.** For `n ≤ 1` the curvature radius is `⊤`
(`curvatureRadius_eq_top_of_finrank_le_one`), so every form of Prop 16.1 holds outright
(`canonicalCodimTwoRegularityGen_of_finrank_le_one`, `epsRegCodimTwoDomain_of_finrank_le_one`).
For `n ≥ 2` the proof below runs at every `n`; the only dimension condition used by a child,
`2 ≤ finrank E` in `limitFromStrongSplitting_frontier`, is supplied by this case split.

**Open children at general `n`** (every proved child is discharged):

* `LimitRowSmoothConvergenceAlongStatement E` (Paper II, Theorem 9.31 along rows);
* `LimitRowWindowNashTransferStatement E` (`Thm_NN_in_limit` (a), (c));
* `∀ d, EuclideanParabolicInteriorStatement d` (Euclidean parabolic interior estimate);
* `HamiltonChartMetricTensorStatement E` (Hamilton's coordinate tensor lemma);
* `CodimTwoConeLocalChartsStatementGen E n` (`Thm_limit_from_almost_cone`, local charts);
* `CodimTwoRegularSliceAtAgeStatement E n` (regular slice at an age, mass capture);
* `AlmostConeSliceRadialCompactnessStatement E (codimTwoSplitDim n)` and the three defect
  children `AlmostConeSliceHessDefectChartStatement`, `AlmostConeSliceHessDefectSmallStatement`,
  `AlmostConeSliceEnergyDefectSmallStatement` at `codimTwoSplitDim n` (Theorem 15.80 slice).

Composition only.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat RicciFlow.Analysis.Heat.ParabolicInterior
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Low dimensions -/

/-- **Prop 16.1 in dimension at most one, unconditionally**: there are no bad rows. -/
theorem canonicalCodimTwoRegularityGen_of_finrank_le_one {n : ℕ}
    (hdim : Module.finrank ℝ E = n) (hn : n ≤ 1) :
    CanonicalCodimTwoRegularityGen.{u} E n :=
  canonicalCodimTwoRegularityGen_of_children hdim
    (fun _ _ X _ => ((X 0).not_finrank_le_one hdim hn).elim)
    (fun _ _ X _ _ _ _ _ => (X 0).not_finrank_le_one hdim hn)

/-- **Prop 16.1 on closed unit sources in dimension at most one, unconditionally**: the
curvature radius is `⊤`. -/
theorem epsRegCodimTwoDomain_of_finrank_le_one (hdim : Module.finrank ℝ E ≤ 1) :
    EpsRegCodimTwoDomainStatement.{u} E := by
  intro _
  refine ⟨1, one_pos, fun ε _ X r _ _ _ _ _ => ?_⟩
  rw [ClosedUnitRicciSource.radius, curvatureRadius_eq_top_of_finrank_le_one _ hdim]
  exact le_top

/-! ## The proved and open inputs, composed -/

/-- The regular star statement over its one open child. -/
theorem limitRowRegularStar_open
    (hnash : LimitRowWindowNashTransferStatement.{u} E) : LimitRowRegularStarStatement.{u} E :=
  limitRowRegularStar_of_children hnash limitRowWindowRowChart

/-- Compact capture of the regular part over the two open row children. -/
theorem regularPartCompactCapture_open {n : ℕ}
    (hA : LimitRowSmoothConvergenceAlongStatement.{u} E)
    (hnash : LimitRowWindowNashTransferStatement.{u} E) :
    RegularPartCompactCaptureStatement.{u} E n :=
  regularPartCompactCapture_of_along hA (limitRowRegularStar_open hnash)

/-- Strong splitting slice compactness over the two open analytic children. -/
theorem strongSplittingSliceCompactness_open {k : ℕ}
    (hEuc : ∀ d : ℕ, EuclideanParabolicInteriorStatement d)
    (htensor : HamiltonChartMetricTensorStatement.{u} E) :
    StrongSplittingSliceCompactnessStatement.{u} E k :=
  strongSplittingSliceCompactness_of_children
    (strongSplittingSliceCoordinateBound_of_children
      (parabolicInteriorChartBound_of_children E hEuc sliceChartLaplacianFormula
        (chartVolumeLower E))
      (ricciFlowChartMetricFamilyBound_of_tensor E htensor))

/-- The regular part of an `𝔽`-limit of bad rows is flat, in dimension `≥ 2`. -/
theorem codimTwoLimitRegularFlatGen_open {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (hn : 2 ≤ n)
    (hA : LimitRowSmoothConvergenceAlongStatement.{u} E)
    (hnash : LimitRowWindowNashTransferStatement.{u} E)
    (hEuc : ∀ d : ℕ, EuclideanParabolicInteriorStatement d)
    (htensor : HamiltonChartMetricTensorStatement.{u} E) :
    CodimTwoLimitRegularFlatGen.{u} E n :=
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  codimTwoLimitRegularFlatGen_of_limitFromStrongSplitting'
    (regularChartSliceConvergence'_of_engine
      (limitRowSliceEngine_of_children limitRowChartTimesNhd (limitRowRegularStar_open hnash)
        (limitRowSmoothSetSlice_of_along hA)))
    (limitFromStrongSplitting_frontier (by omega) hEuc htensor) splitFlatness

/-- The flat-limit scalar step, in dimension `≥ 2`. -/
theorem codimTwoFlatLimitScalarGen_open {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (hn : 2 ≤ n)
    (hA : LimitRowSmoothConvergenceAlongStatement.{u} E)
    (hnash : LimitRowWindowNashTransferStatement.{u} E)
    (hEuc : ∀ d : ℕ, EuclideanParabolicInteriorStatement d)
    (htensor : HamiltonChartMetricTensorStatement.{u} E) :
    CodimTwoFlatLimitScalarStatementGen.{u} E n :=
  codimTwoFlatLimitScalarGen_of_smooth_flat
    (regularPartSmoothConvergence_of_capture (regularScaleScalarCapture_of_along hA)
      (regularPartCompactCapture_open hA hnash))
    (codimTwoLimitRegularFlatGen_open hdim hn hA hnash hEuc htensor)

/-- The cone slice limit, in every dimension. -/
theorem codimTwoConeSliceLimitGen_open {n : ℕ}
    (hA : LimitRowSmoothConvergenceAlongStatement.{u} E)
    (hnash : LimitRowWindowNashTransferStatement.{u} E)
    (hEuc : ∀ d : ℕ, EuclideanParabolicInteriorStatement d)
    (htensor : HamiltonChartMetricTensorStatement.{u} E)
    (hLocal : CodimTwoConeLocalChartsStatementGen.{u} E n)
    (hSlice : CodimTwoRegularSliceAtAgeStatement.{u} E n)
    (hCmp : AlmostConeSliceRadialCompactnessStatement.{u} E (codimTwoSplitDim n))
    (hHc : AlmostConeSliceHessDefectChartStatement.{u} E (codimTwoSplitDim n))
    (hHs : AlmostConeSliceHessDefectSmallStatement.{u} E (codimTwoSplitDim n))
    (hEs : AlmostConeSliceEnergyDefectSmallStatement.{u} E (codimTwoSplitDim n)) :
    CodimTwoConeSliceLimitStatementGen.{u} E n :=
  have hRad : RegularPartSmallRadiusAtAgeStatement.{u} E n :=
    regularPartSmallRadiusAtAge_of_capture (regularPartCompactCapture_open hA hnash)
  codimTwoConeSliceLimitGen_of_open_children
    (codimTwoConeFamilyGen_of_children (codimTwoConeChartsGen_of_children hLocal)
      (codimTwoConeChartMassGen n))
    (codimTwoConeTightnessGen_of_radius_radial hRad
      (codimTwoRadialNullAtAgeGen_of_sliceLimit hRad
        (codimTwoRadialSliceLimit_of_children hSlice
          (strongSplittingSliceCompactness_open hEuc htensor)
          (codimTwoAlmostConeSlice_of_open_children hCmp hHc hHs hEs))))
    (codimTwoSliceGradientBoundGen n)

/-! ## Proposition 16.1 -/

/-- **Prop 16.1 (`Prop_eps_reg_codim_2`) in the model `E`, every dimension `n`**, over the
open children only. For `n ≤ 1` the children are not used. -/
theorem prop161_frontier {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (hA : LimitRowSmoothConvergenceAlongStatement.{u} E)
    (hnash : LimitRowWindowNashTransferStatement.{u} E)
    (hEuc : ∀ d : ℕ, EuclideanParabolicInteriorStatement d)
    (htensor : HamiltonChartMetricTensorStatement.{u} E)
    (hLocal : CodimTwoConeLocalChartsStatementGen.{u} E n)
    (hSlice : CodimTwoRegularSliceAtAgeStatement.{u} E n)
    (hCmp : AlmostConeSliceRadialCompactnessStatement.{u} E (codimTwoSplitDim n))
    (hHc : AlmostConeSliceHessDefectChartStatement.{u} E (codimTwoSplitDim n))
    (hHs : AlmostConeSliceHessDefectSmallStatement.{u} E (codimTwoSplitDim n))
    (hEs : AlmostConeSliceEnergyDefectSmallStatement.{u} E (codimTwoSplitDim n)) :
    CanonicalCodimTwoRegularityGen.{u} E n := by
  rcases le_or_gt n 1 with hn | hn
  · exact canonicalCodimTwoRegularityGen_of_finrank_le_one hdim hn
  · exact canonicalCodimTwoRegularityGen_frontier hdim
      (codimTwoFlatLimitScalarGen_open hdim hn hA hnash hEuc htensor)
      (codimTwoConeSliceLimitGen_open hA hnash hEuc htensor hLocal hSlice hCmp hHc hHs hEs)
      (codimTwoHalfSpaceDegreeGen n)

/-- **Prop 16.1 on closed unit sources, every dimension**, splitting dimension
`finrank E - 1`, every tolerance `ε ∈ (0, ε₀]`. -/
theorem prop161_domain_frontier
    (hA : LimitRowSmoothConvergenceAlongStatement.{u} E)
    (hnash : LimitRowWindowNashTransferStatement.{u} E)
    (hEuc : ∀ d : ℕ, EuclideanParabolicInteriorStatement d)
    (htensor : HamiltonChartMetricTensorStatement.{u} E)
    (hLocal : CodimTwoConeLocalChartsStatementGen.{u} E (Module.finrank ℝ E))
    (hSlice : CodimTwoRegularSliceAtAgeStatement.{u} E (Module.finrank ℝ E))
    (hCmp : AlmostConeSliceRadialCompactnessStatement.{u} E
      (codimTwoSplitDim (Module.finrank ℝ E)))
    (hHc : AlmostConeSliceHessDefectChartStatement.{u} E
      (codimTwoSplitDim (Module.finrank ℝ E)))
    (hHs : AlmostConeSliceHessDefectSmallStatement.{u} E
      (codimTwoSplitDim (Module.finrank ℝ E)))
    (hEs : AlmostConeSliceEnergyDefectSmallStatement.{u} E
      (codimTwoSplitDim (Module.finrank ℝ E))) :
    EpsRegCodimTwoDomainStatement.{u} E := by
  rcases le_or_gt (Module.finrank ℝ E) 1 with hn | hn
  · exact epsRegCodimTwoDomain_of_finrank_le_one hn
  · have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
    exact epsRegCodimTwoDomain_of_native' (nativeCodimTwoRegularity_of_gen rfl
      (prop161_frontier rfl hA hnash hEuc htensor hLocal hSlice hCmp hHc hHs hEs))

/-- **Prop 16.1 in the canonical model `ℝⁿ`, every dimension `n`.** -/
theorem prop161_canonical_frontier {n : ℕ}
    (hA : LimitRowSmoothConvergenceAlongStatement.{u} (EuclideanSpace ℝ (Fin n)))
    (hnash : LimitRowWindowNashTransferStatement.{u} (EuclideanSpace ℝ (Fin n)))
    (hEuc : ∀ d : ℕ, EuclideanParabolicInteriorStatement d)
    (htensor : HamiltonChartMetricTensorStatement.{u} (EuclideanSpace ℝ (Fin n)))
    (hLocal : CodimTwoConeLocalChartsStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hSlice : CodimTwoRegularSliceAtAgeStatement.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hCmp : AlmostConeSliceRadialCompactnessStatement.{u} (EuclideanSpace ℝ (Fin n))
      (codimTwoSplitDim n))
    (hHc : AlmostConeSliceHessDefectChartStatement.{u} (EuclideanSpace ℝ (Fin n))
      (codimTwoSplitDim n))
    (hHs : AlmostConeSliceHessDefectSmallStatement.{u} (EuclideanSpace ℝ (Fin n))
      (codimTwoSplitDim n))
    (hEs : AlmostConeSliceEnergyDefectSmallStatement.{u} (EuclideanSpace ℝ (Fin n))
      (codimTwoSplitDim n)) :
    CanonicalCodimTwoRegularity.{u} n :=
  (canonicalCodimTwoRegularityGen_euclidean_iff n).mp
    (prop161_frontier finrank_euclideanSpace_fin hA hnash hEuc htensor hLocal hSlice hCmp hHc
      hHs hEs)

/-! ## Corollary 16.2 -/

/-- **Cor 16.2 (working assumption at `Δ = 2`) on closed unit sources, every dimension.** -/
theorem cor162_frontier
    (hA : LimitRowSmoothConvergenceAlongStatement.{u} E)
    (hnash : LimitRowWindowNashTransferStatement.{u} E)
    (hEuc : ∀ d : ℕ, EuclideanParabolicInteriorStatement d)
    (htensor : HamiltonChartMetricTensorStatement.{u} E)
    (hLocal : CodimTwoConeLocalChartsStatementGen.{u} E (Module.finrank ℝ E))
    (hSlice : CodimTwoRegularSliceAtAgeStatement.{u} E (Module.finrank ℝ E))
    (hCmp : AlmostConeSliceRadialCompactnessStatement.{u} E
      (codimTwoSplitDim (Module.finrank ℝ E)))
    (hHc : AlmostConeSliceHessDefectChartStatement.{u} E
      (codimTwoSplitDim (Module.finrank ℝ E)))
    (hHs : AlmostConeSliceHessDefectSmallStatement.{u} E
      (codimTwoSplitDim (Module.finrank ℝ E)))
    (hEs : AlmostConeSliceEnergyDefectSmallStatement.{u} E
      (codimTwoSplitDim (Module.finrank ℝ E))) :
    WorkingAssumptionStatement.{u} E 2 :=
  workingAssumptionTwo_of_children
    (prop161_domain_frontier hA hnash hEuc htensor hLocal hSlice hCmp hHc hHs hEs)

/-- **Cor 16.2 in the canonical model `ℝⁿ`, every dimension `n`.** -/
theorem cor162_canonical_frontier {n : ℕ}
    (hA : LimitRowSmoothConvergenceAlongStatement.{u} (EuclideanSpace ℝ (Fin n)))
    (hnash : LimitRowWindowNashTransferStatement.{u} (EuclideanSpace ℝ (Fin n)))
    (hEuc : ∀ d : ℕ, EuclideanParabolicInteriorStatement d)
    (htensor : HamiltonChartMetricTensorStatement.{u} (EuclideanSpace ℝ (Fin n)))
    (hLocal : CodimTwoConeLocalChartsStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hSlice : CodimTwoRegularSliceAtAgeStatement.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hCmp : AlmostConeSliceRadialCompactnessStatement.{u} (EuclideanSpace ℝ (Fin n))
      (codimTwoSplitDim n))
    (hHc : AlmostConeSliceHessDefectChartStatement.{u} (EuclideanSpace ℝ (Fin n))
      (codimTwoSplitDim n))
    (hHs : AlmostConeSliceHessDefectSmallStatement.{u} (EuclideanSpace ℝ (Fin n))
      (codimTwoSplitDim n))
    (hEs : AlmostConeSliceEnergyDefectSmallStatement.{u} (EuclideanSpace ℝ (Fin n))
      (codimTwoSplitDim n)) :
    CanonicalSplittingRegularity.{u} n 2 :=
  canonicalSplittingRegularity_two_of_codimTwo
    (prop161_canonical_frontier hA hnash hEuc htensor hLocal hSlice hCmp hHc hHs hEs)

end RicciFlow.Bamler.Structure
