/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.LocalSignPullback
import DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.BasisIdentityOffCenter

/-! # Genuine Hessian forcing in one fixed, possibly off-center, chart -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual intrinsic Hessian identity gives its actual coordinate forcing,
throughout one fixed chart, not only at its center. -/
theorem centeredLimit_hessian_forcing_in_chart
    (G : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯) (p : M) (a b c : ℝ)
    (hH : ∀ y, ∀ v w : TangentSpace I y,
      hessFun G u y v w = (a*G.inner y v w-b*ricciTensor G y v w)/c)
    {z : E} (hz : z ∈ (extChartAt I p).target) (i j : Fin (Module.finrank ℝ E)) :
    chartHessianTensor G p u i j ((extChartAt I p).symm z) =
      (a*chartGramOnE G p i j z-b*chartRicciTensor G p i j z)/c := by
  let x := (extChartAt I p).symm z
  have hx : x ∈ (extChartAt I p).source := (extChartAt I p).map_target hz
  have hxchart : x ∈ (chartAt H p).source := by
    simpa only [extChartAt_source_eq_chartAt_source] using hx
  have hxgood : x ∈ chartLeviCivitaGoodSet (I := I) p :=
    (mem_chartLeviCivitaGoodSet_iff_mem_extChartAt_source p x).mpr hx
  have hh := hH x (chartBasisVecFiber (I := I) p i x) (chartBasisVecFiber (I := I) p j x)
  rw [hessFun_eq_abstract G u.contMDiff x,
    chartAlphaMatrixIdentity_holds G p u.contMDiff hxchart i j,
    ricciTensor_chartBasisVec_alpha_eq G p i j hxgood] at hh
  simpa only [x, (extChartAt I p).right_inv hz, chartGramOnE_def, chartGramMatrix_apply] using hh

end General
end RicciFlow.VolumeDichotomy
