/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.Cone.AngularFrames
import DifferentialGeometry.Geometry.Connection.LeviCivita.Chart.Koszul
import DifferentialGeometry.Geometry.Metric.ConeChart.Connection

/-! The radial Christoffel symbol of the positive cone in the original angular charts. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
open Metric.SplitCone DifferentialGeometry.Geometry Geometry.Connection Geometry.Operator
open Geometry.Riemannian
open Geometry.Riemannian.Geodesic Tensor.Coordinates TensorMetric Tensor.Tensor0SRiemannian
open PDE.RicciFlow.Perelman.KappaSolutions Integral.Measure Integral.DivergenceTheorem
local notation:max "Euc" d:arg => EuclideanSpace ℝ (Fin d)
local notation:max "ConeModel" d:arg => ModelWithCorners.prod 𝓘(ℝ) (𝓡 d)
variable {m : ℕ} {Z : Type*} [TopologicalSpace Z]

private theorem angularGram_differentiableAt [ChartedSpace (Euc m) Z] [IsManifold (𝓡 m) ∞ Z]
    (g : SmoothRiemannianMetric (𝓡 m) Z) (z : Z) {a : Euc m}
    (ha : a ∈ (extChartAt (𝓡 m) z).target) :
    DifferentiableAt ℝ (fun b => chartGramBilin g z ((extChartAt (𝓡 m) z).symm b)) a := by
  change DifferentiableAt ℝ (fun b =>
    ∑ i : Fin (Module.finrank ℝ (Euc m)), ∑ j : Fin (Module.finrank ℝ (Euc m)),
    chartGramOnE g z i j b • (chartCoordCLM (Euc m) i).smulRight (chartCoordCLM (Euc m) j)) a
  refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => ?_
  exact (chartGramOnE_differentiableAt_int g z i j
    (by rwa [(isOpen_extChartAt_target z).interior_eq])).smul_const _

variable [ChartedSpace (Euc m) Z] [IsManifold (𝓡 m) ∞ Z] [T2Space Z]

theorem chartGramBilin_smoothConeMetric (g : SmoothRiemannianMetric (𝓡 m) Z)
    (p : positiveRadius × Z) :
    ∀ y ∈ (extChartAt (ConeModel m) p).target,
      chartGramBilin (smoothConeMetric g) p ((extChartAt (ConeModel m) p).symm y) =
      coneForm (fun b => chartGramBilin g p.2 ((extChartAt (𝓡 m) p.2).symm b)) y := by
  intro y hy
  let x := (extChartAt (ConeModel m) p).symm y
  have hx : x ∈ (extChartAt (ConeModel m) p).source := (extChartAt (ConeModel m) p).map_target hy
  rw [extChartAt_source] at hx
  have hZ : x.2 ∈ (chartAt (Euc m) p.2).source := hx.2
  have hcoord :=
    (positiveCone_extChartAt p x).symm.trans ((extChartAt (ConeModel m) p).right_inv hy)
  have hr : x.1.val = y.1 := congrArg Prod.fst hcoord
  have hz : x.2 = (extChartAt (𝓡 m) p.2).symm y.2 := rfl
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [coneForm_apply]
  change chartGramBilin (smoothConeMetric g) p x v w = _
  simp only [chartGramBilin_eq_innerJinv, modelInnerAt_apply, chartJinv_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  rw [positiveCone_trivFromE p x hZ, positiveCone_trivFromE p x hZ]
  erw [smoothConeMetric_inner g x]
  rw [hr, hz]

/-- The radial component of the cone connection applied to two chart angular vectors. -/
theorem chartChristoffelContraction_smoothConeMetric_fst (g : SmoothRiemannianMetric (𝓡 m) Z)
    (p : positiveRadius × Z) :
    ∀ y ∈ (extChartAt (ConeModel m) p).target, ∀ v w : (Euc m),
      (chartChristoffelContraction (smoothConeMetric g) p (0, v) (0, w) y).1 =
        -y.1 * chartGramBilin g p.2 ((extChartAt (𝓡 m) p.2).symm y.2) v w := by
  intro y hy v w
  let h := fun b => chartGramBilin g p.2 ((extChartAt (𝓡 m) p.2).symm b)
  have he : (fun b => chartGramBilin (smoothConeMetric g) p ((extChartAt (ConeModel m) p).symm b))
      =ᶠ[𝓝 y] coneForm h := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hy] with b hb
    exact chartGramBilin_smoothConeMetric g p b hb
  have hz : y.2 ∈ (extChartAt (𝓡 m) p.2).target := by
    rw [extChartAt_prod] at hy
    exact hy.2
  have hd := angularGram_differentiableAt g p.2 hz
  have H := DFunLike.congr_fun (chartChristoffelContraction_flat_eq_koszul (smoothConeMetric g) p
    (by rwa [(isOpen_extChartAt_target p).interior_eq]) (0, v) (0, w)) (1, 0)
  rw [he.eq_of_nhds, he.fderiv_eq, coneForm_apply, MetricKoszul.koszul_cov_apply] at H
  simp only [h, fderiv_coneForm_apply hd, map_zero, zero_apply, mul_zero, add_zero, mul_one] at H
  linarith

end DifferentialGeometry.FourManifold
