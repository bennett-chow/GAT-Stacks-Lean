/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartAmbientApproximationCore
import RicciFlow.Bamler.Structure.SliceChartAmbientApproximationGram

/-! # Almost isometric charts with almost linear coordinates

Assembly of `SliceChartAmbientApproximationStatement`. Apply the `C¹` child with
tolerance `min θ (1/10)`. Its chart and derivative clauses imply those for `θ`,
and the pointwise Gram lemma gives the determinant bound `4`.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- Bamler III, Lemma `Lem_almost_eucl_slice_loc` (b), chart form, from its
open analytic child `SliceChartC1ApproximationStatement`: the Gram
determinant clause follows from the chart and derivative clauses. -/
theorem sliceChartAmbientApproximation_of_c1Approximation
    (hC : SliceChartC1ApproximationStatement.{u, uE}) :
    SliceChartAmbientApproximationStatement.{u, uE} := by
  intro A θ hθ
  set θ' := min θ (1 / 10) with hθ'
  have hθ'0 : 0 < θ' := lt_min hθ (by norm_num)
  have hθ'θ : θ' ≤ θ := min_le_left _ _
  have hθ'10 : θ' ≤ 1 / 10 := min_le_right _ _
  obtain ⟨η₀, ρ₀, hη₀, hρ₀, H⟩ := hC A θ' hθ'0
  refine ⟨η₀, ρ₀, hη₀, hρ₀, ?_⟩
  intro E _ _ _ hE X e δ y h0 hreg hy q t η s B ht hη hs h1 h2 h3 hcr hent hB hBs g4 yt x hx
  obtain ⟨ψ, Lc, hLc, hψ0, hsrc, hiso, hC1⟩ :=
    H E hE X e δ y h0 hreg hy q t η s B ht hη hs h1 h2 h3 hcr hent hB hBs x hx
  refine ⟨ψ, Lc, hLc, hψ0, hsrc, fun v hv ev => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨hl, hu⟩ := hiso v hv ev
    have hn := sq_nonneg ‖ev‖
    constructor
    · nlinarith
    · nlinarith
  · exact ⟨(hC1 v hv).1, (hC1 v hv).2.trans hθ'θ⟩
  · exact spatialTwoScalarGram_det_le_four_of_chart_close g4 ψ yt Lc hθ'0.le hθ'10 hLc
      (hsrc hv) (fun ev => (hiso v hv ev).1) (hC1 v hv).1 (hC1 v hv).2

end RicciFlow.Bamler.Structure
