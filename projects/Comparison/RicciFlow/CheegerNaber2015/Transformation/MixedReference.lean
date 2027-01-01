/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Mixed gradient moments on a reference ball

The mixed coefficients in the triangular correction are actual averages of
gradient pairings. Scalar gradient bounds give their required second moments.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ProbabilityTheory

namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The normalized second moment of a mixed gradient pairing on a positive-radius
ball is bounded by the square of the product of the scalar gradient bounds. -/
theorem gradient_pairing_second_moment_on_ball (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (o : M) {r : ℝ} (hr : 0 < r)
    {f h : M → ℝ} {A B : ℝ} (hA : 0 ≤ A)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g o r))
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h (riemannianBallOf g o r))
    (hfb : ∀ x ∈ riemannianBallOf g o r, Real.sqrt (normGradSqFun g f x) ≤ A)
    (hhb : ∀ x ∈ riemannianBallOf g o r, Real.sqrt (normGradSqFun g h x) ≤ B) :
    let ν := (riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]
    let w := fun x => g.inner x (gradFun g f x) (gradFun g h x)
    MemLp w 2 ν ∧ (∫ x, w x ^ 2 ∂ν) ≤ (A * B) ^ 2 := by
  let ν := (riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]
  let w := fun x => g.inner x (gradFun g f x) (gradFun g h x)
  let : IsProbabilityMeasure ν := isProbabilityMeasure_cond_riemannianBall g hg o hr
  have hopen : IsOpen (riemannianBallOf g o r) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hm : AEStronglyMeasurable w ν :=
    ((contMDiffOn_inner_gradFun g hopen hf hh).continuousOn.aestronglyMeasurable
      hopen.measurableSet).smul_measure _
  have hb : ∀ᵐ x ∂ν, ‖w x‖ ≤ A * B := by
    filter_upwards [ProbabilityTheory.ae_cond_mem (μ := riemannianVolumeMeasure I M g)
      hopen.measurableSet] with x hx
    exact (g.abs_metric_inner_le_sqrt_metric_quadratic x _ _).trans
      (mul_le_mul (hfb x hx) (hhb x hx) (Real.sqrt_nonneg _) hA)
  have hLp : MemLp w 2 ν := MemLp.of_bound hm _ hb
  refine ⟨hLp, ?_⟩
  calc
    (∫ x, w x ^ 2 ∂ν) ≤ ∫ _ : M, (A * B) ^ 2 ∂ν := by
      apply integral_mono_ae hLp.integrable_sq (integrable_const _)
      filter_upwards [hb] with x hx
      simpa only [Real.norm_eq_abs, sq_abs] using
        sq_le_sq₀ (norm_nonneg (w x)) ((norm_nonneg _).trans hx) |>.mpr hx
    _ = (A * B) ^ 2 := by simp

end DifferentialGeometry
