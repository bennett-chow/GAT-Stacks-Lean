/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.TransverseMetric
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.ConeFrames
import DifferentialGeometry.Geometry.Connection.LeviCivita.Chart.Koszul
import DifferentialGeometry.Geometry.Metric.ConeChart.Connection

/-! The radial Christoffel symbol of the positive cone in the original angular charts. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace Metric.SplitCone
open DifferentialGeometry Geometry Geometry.Connection Geometry.Operator Geometry.Riemannian
open Geometry.Riemannian.Geodesic Tensor.Coordinates TensorMetric Tensor.Tensor0SRiemannian
open PDE.RicciFlow.Perelman.KappaSolutions Integral.Measure Integral.DivergenceTheorem
variable {n k : ℕ} {Z : Type*} [MetricSpace Z]
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "𝓣" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 2)

private theorem angularGram_differentiableAt [ChartedSpace V Z] [IsManifold (𝓡 2) ∞ Z]
    (g : SmoothRiemannianMetric (𝓡 2) Z) (z : Z) {a : V} (ha : a ∈ (extChartAt (𝓡 2) z).target) :
    DifferentiableAt ℝ (fun b => chartGramBilin g z ((extChartAt (𝓡 2) z).symm b)) a := by
  change DifferentiableAt ℝ (fun b =>
    ∑ i : Fin (Module.finrank ℝ V), ∑ j : Fin (Module.finrank ℝ V),
    chartGramOnE g z i j b • (chartCoordCLM V i).smulRight (chartCoordCLM V j)) a
  refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => ?_
  exact (chartGramOnE_differentiableAt_int g z i j
    (by rwa [(isOpen_extChartAt_target z).interior_eq])).smul_const _

theorem chartGramBilin_transverseMetric (S : SmoothSurfaceLink n k Z) (p : positiveRadius × Z) :
    letI := S.linkAtlas
    letI := S.linkManifold
    ∀ y ∈ (extChartAt 𝓣 p).target, chartGramBilin (transverseMetric S) p ((extChartAt 𝓣 p).symm y) =
      coneForm (fun b => chartGramBilin S.linkMetric p.2 ((extChartAt (𝓡 2) p.2).symm b)) y := by
  let := S.linkAtlas
  let := S.linkManifold
  intro y hy
  let x := (extChartAt 𝓣 p).symm y
  have hx : x ∈ (extChartAt 𝓣 p).source := (extChartAt 𝓣 p).map_target hy
  rw [extChartAt_source] at hx
  have hZ : x.2 ∈ (chartAt V p.2).source := hx.2
  have hcoord := (transverse_extChartAt p x).symm.trans ((extChartAt 𝓣 p).right_inv hy)
  have hr : x.1.val = y.1 := congrArg Prod.fst hcoord
  have hz : x.2 = (extChartAt (𝓡 2) p.2).symm y.2 := rfl
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [coneForm_apply]
  change chartGramBilin (transverseMetric S) p x v w = _
  simp only [chartGramBilin_eq_innerJinv, modelInnerAt_apply, chartJinv_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  rw [transverse_trivFromE p x hZ, transverse_trivFromE p x hZ]
  erw [transverseMetric_inner S x]
  rw [hr, hz]

/-- The radial component of the cone connection applied to two chart angular vectors. -/
theorem chartChristoffelContraction_transverseMetric_fst (S : SmoothSurfaceLink n k Z)
    (p : positiveRadius × Z) :
    letI := S.linkAtlas
    letI := S.linkManifold
    ∀ y ∈ (extChartAt 𝓣 p).target, ∀ v w : V,
      (chartChristoffelContraction (transverseMetric S) p (0, v) (0, w) y).1 =
        -y.1 * chartGramBilin S.linkMetric p.2 ((extChartAt (𝓡 2) p.2).symm y.2) v w := by
  let := S.linkAtlas
  let := S.linkManifold
  intro y hy v w
  let h := fun b => chartGramBilin S.linkMetric p.2 ((extChartAt (𝓡 2) p.2).symm b)
  have he : (fun b => chartGramBilin (transverseMetric S) p ((extChartAt 𝓣 p).symm b)) =ᶠ[𝓝 y]
      coneForm h := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hy] with b hb
    exact chartGramBilin_transverseMetric S p b hb
  have hz : y.2 ∈ (extChartAt (𝓡 2) p.2).target := by
    rw [extChartAt_prod] at hy
    exact hy.2
  have hd := angularGram_differentiableAt S.linkMetric p.2 hz
  have H := DFunLike.congr_fun (chartChristoffelContraction_flat_eq_koszul (transverseMetric S) p
    (by rwa [(isOpen_extChartAt_target p).interior_eq]) (0, v) (0, w)) (1, 0)
  rw [he.eq_of_nhds, he.fderiv_eq, coneForm_apply, MetricKoszul.koszul_cov_apply] at H
  simp only [h, fderiv_coneForm_apply hd, map_zero, zero_apply, mul_zero, add_zero, mul_one] at H
  linarith

end Metric.SplitCone
