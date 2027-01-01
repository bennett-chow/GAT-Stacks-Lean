/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.OneFormIntegratedEnergy
import RicciFlow.Analysis.Calculus.ExponentialComparison

/-! Geometric L² bounds for one-form heat from a scalar-curvature lower bound. -/

noncomputable section
open Set Bundle MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual evolving L² energy obeys exponential comparison whenever
scalar curvature is bounded below. No scalar heat kernel is required. -/
theorem IsOneFormHeatSolution.integral_normSq_le_exp_mul
    {g : ℝ → SmoothRiemannianMetric I M} {s t C : ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc s t ×ˢ univ))
    {alpha : ℝ → Tensor0SField (I := I) (M := M) ∞ 1}
    (ha : IsOneFormHeatSolution g s t alpha)
    (hflow : ∀ r ∈ Ioo s t, ∀ x (v w : TangentSpace I x),
      HasDerivAt (fun a => (g a).inner x v w) (-2 * ricciTensor (g r) x v w) r)
    (hR : ∀ r ∈ Ioo s t, ∀ x, -C ≤ metricScalarAt (g r) x)
    {u v : ℝ} (hu : u ∈ Icc s t) (hv : v ∈ Icc s t) (huv : u ≤ v) :
    (∫ x, normSq0S (g v) x 1 (alpha v x) ∂riemannianVolumeMeasure I M (g v)) ≤
      Real.exp (C * (v - u)) *
        ∫ x, normSq0S (g u) x 1 (alpha u x) ∂riemannianVolumeMeasure I M (g u) := by
  let energy := fun r => ∫ x, normSq0S (g r) x 1 (alpha r x)
    ∂riemannianVolumeMeasure I M (g r)
  have hd (r : ℝ) (hr : r ∈ Ioo s t) :=
    ha.hasDerivAt_integral_normSq hg hr (hflow r hr)
  apply le_exp_mul_of_deriv_le (ha.continuousOn_integral_normSq hg)
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt) ?_ hu hv huv
  intro r hr
  rw [(hd r hr).deriv]
  let μ := riemannianVolumeMeasure I M (g r)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g r)
  let N := fun x => normSq0S (g r) x 1 (alpha r x)
  have hiN : Integrable N μ :=
    (normSq0S_smooth (g r) (alpha r)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hiR : Integrable (fun x => metricScalarAt (g r) x * N x) μ :=
    Continuous.integrable_of_hasCompactSupport
      ((metricScalar_smooth (g r)).continuous.mul (normSq0S_smooth (g r) (alpha r)).continuous)
      (HasCompactSupport.of_compactSpace _)
  have hcurv : -C * (∫ x, N x ∂μ) ≤ ∫ x, metricScalarAt (g r) x * N x ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (hiN.const_mul (-C)) hiR fun x =>
      mul_le_mul_of_nonneg_right (hR r hr x) (normSq0S_nonneg (g r) x 1 _)
  have hD : 0 ≤ ∫ x, normSq0S (g r) x 2 (metricNabla0S (g r) (alpha r) x) ∂μ :=
    integral_nonneg fun x => normSq0S_nonneg (g r) x 2 _
  change -2 * _ - (∫ x, metricScalarAt (g r) x * N x ∂μ) ≤ C * ∫ x, N x ∂μ
  linarith

end RicciFlow.Analysis.Heat.Evolving
