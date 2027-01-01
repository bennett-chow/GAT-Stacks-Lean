/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Splitting.Component
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity

/-!
# From mean absolute Gram error to mean squared Gram error

At the end of the transformation argument, (3.120) bounds a mean absolute
error. A componentwise gradient bound supplies the uniform factor needed
for the squared error in Definition 1.20(2).
-/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On the actual ball, a uniform scalar gradient bound upgrades the normalized
absolute Gram error about any target inner product to a squared error bound. -/
theorem lintegral_sq_gram_error_on_ball_le (g : SmoothRiemannianMetric I M)
    (f h : M → ℝ) (o : M) (r c : ℝ) {C : ℝ}
    (hf : ∀ x ∈ riemannianBallOf g o r,
      Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) ≤ C)
    (hh : ∀ x ∈ riemannianBallOf g o r,
      Real.sqrt (g.inner x (gradFun g h x) (gradFun g h x)) ≤ C) :
    (∫⁻ x, ENNReal.ofReal ((g.inner x (gradFun g f x) (gradFun g h x) - c) ^ 2)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]) ≤
        ENNReal.ofReal (C ^ 2 + |c|) *
          ∫⁻ x, ENNReal.ofReal |g.inner x (gradFun g f x) (gradFun g h x) - c|
            ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r] := by
  have hU : IsOpen (riemannianBallOf g o r) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hK : 0 ≤ C ^ 2 + |c| := add_nonneg (sq_nonneg _) (abs_nonneg _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ProbabilityTheory.ae_cond_mem hU.measurableSet] with x hx
  let G := g.inner x (gradFun g f x) (gradFun g h x)
  have hG : |G| ≤ C ^ 2 := by
    rw [sq]
    exact (g.abs_metric_inner_le_sqrt_metric_quadratic x _ _).trans
      (mul_le_mul (hf x hx) (hh x hx) (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans (hf x hx)))
  have hdiff : |G - c| ≤ C ^ 2 + |c| :=
    (abs_sub _ _).trans (add_le_add_left hG _)
  rw [← ENNReal.ofReal_mul hK]
  apply ENNReal.ofReal_le_ofReal
  change (G - c) ^ 2 ≤ (C ^ 2 + |c|) * |G - c|
  calc
    _ = |G - c| * |G - c| := by rw [← sq, sq_abs]
    _ ≤ _ := mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)

end DifferentialGeometry
