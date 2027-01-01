/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Heat.Kernel.PointwiseForcing
import DifferentialGeometry.Analysis.Heat.Kernel.Smoothness

/-! # Pointwise linearity of the constructed heat evolution on smooth data -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem kernel_mul_integrable (g : SmoothRiemannianMetric I M)
    (f : SmoothScalar g) {r : ℝ} (hr : 0 < r) (x : M) :
    Integrable (fun y => heatKernel g r x y * f.toFun y)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  apply Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
    g _ (HasCompactSupport.of_compactSpace _)
  exact ((continuousOn_heatKernel g).comp_continuous
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    (fun _ => ⟨hr, mem_univ _⟩)).mul f.smooth.continuous

/-- The actual heat evolution preserves sums of smooth data for nonnegative time. -/
theorem scalarHeatFlow_smoothInitial_add (g : SmoothRiemannianMetric I M)
    (f h : SmoothScalar g) {r : ℝ} (hr : 0 ≤ r) (x : M) :
    scalarHeatFlow g (smoothToLp g (f+h)) r x =
      scalarHeatFlow g (smoothToLp g f) r x + scalarHeatFlow g (smoothToLp g h) r x := by
  obtain rfl | hr := hr.eq_or_lt
  · simp only [scalarHeatFlow_smoothInitial_zero_apply]
    rfl
  · rw [← integral_heatKernel_mul_smoothScalar_eq_scalarHeatFlow g (f+h) hr,
      ← integral_heatKernel_mul_smoothScalar_eq_scalarHeatFlow g f hr,
      ← integral_heatKernel_mul_smoothScalar_eq_scalarHeatFlow g h hr]
    change (∫ y, heatKernel g r x y * (f.toFun y + h.toFun y) ∂_) = _
    simp_rw [mul_add]
    exact integral_add (kernel_mul_integrable g f hr x) (kernel_mul_integrable g h hr x)

/-- The actual pointwise heat evolution preserves scalar multiples for nonnegative time. -/
theorem scalarHeatFlow_smoothInitial_smul (g : SmoothRiemannianMetric I M)
    (c : ℝ) (f : SmoothScalar g) {r : ℝ} (hr : 0 ≤ r) (x : M) :
    scalarHeatFlow g (smoothToLp g (c • f)) r x =
      c * scalarHeatFlow g (smoothToLp g f) r x := by
  obtain rfl | hr := hr.eq_or_lt
  · simp only [scalarHeatFlow_smoothInitial_zero_apply]
    rfl
  · rw [← integral_heatKernel_mul_smoothScalar_eq_scalarHeatFlow g (c • f) hr,
      ← integral_heatKernel_mul_smoothScalar_eq_scalarHeatFlow g f hr]
    change (∫ y, heatKernel g r x y * (c * f.toFun y) ∂_) = _
    simp_rw [mul_left_comm (heatKernel g r x _) c]
    exact integral_const_mul _ _

end DifferentialGeometry.Analysis.HeatEquation
