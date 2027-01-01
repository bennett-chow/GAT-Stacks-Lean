/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactWeakChartDerivative
import DifferentialGeometry.Analysis.Elliptic.MetricExtension

/-! Actual scalar gradients and canonical coordinate derivatives. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension DeGiorgi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- A classical scalar gradient pairs with each chart basis vector as the
ordinary derivative of the canonical Euclidean coordinate representative. -/
theorem inner_gradFun_chart_basis_eq_fderiv
    (g : SmoothRiemannianMetric I M) (a : M) {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (hx : x ∈ (chartAt H a).source)
    (i : Fin (Module.finrank ℝ E)) :
    g.inner x (gradFun g f x) (chartBasisVecFiber (I := I) a i x) =
      fderiv ℝ (Chart.chartPushedRaw I a f) (toEuclidean (extChartAt I a x))
        (EuclideanSpace.single i 1) := by
  have hxS : x ∈ (extChartAt I a).source := by simpa only [extChartAt_source] using hx
  have hxT := (extChartAt I a).map_source hxS
  have hyT : toEuclidean (extChartAt I a x) ∈ Chart.chartTargetEuclid (I := I) a :=
    ⟨extChartAt I a x, hxT, rfl⟩
  have heq : Chart.chartPushedRaw I a f =ᶠ[𝓝 (toEuclidean (extChartAt I a x))]
      ((scalarOnE (I := I) a f) ∘ (toEuclidean (E := E)).symm) := by
    filter_upwards [(Chart.chartTargetEuclid_isOpen a).mem_nhds hyT] with y hy
    rw [Chart.chartPushedRaw_apply_of_mem a f hy]
    rfl
  rw [inner_gradFun, mfderiv_chartBasisVecFiber_of_mdifferentiableAt a hf hx
    (by rwa [(isOpen_extChartAt_target (I := I) a).interior_eq]), heq.fderiv_eq,
    (toEuclidean (E := E)).symm.comp_right_fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  change fderiv ℝ (scalarOnE (I := I) a f) (extChartAt I a x) (chartModelBasis E i) = _
  rw [chartModelBasis_apply]
  rfl
end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
