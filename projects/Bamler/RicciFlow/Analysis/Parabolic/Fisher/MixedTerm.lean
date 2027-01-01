/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Integral.SqrtProduct
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.GradientIdentities
import DifferentialGeometry.Analysis.Integration.Measure.GradientPairing
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! # Mixed entropy-gradient terms from finite weighted energy -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The actual mixed pairing is integrable with its sharp Cauchy--Schwarz
bound. The weight need not be bounded or solve any equation. In fact its
canonical gradient suffices without an extra smoothness hypothesis. -/
theorem integrable_mixed_entropy_gradient
    (g : SmoothRiemannianMetric I M) (μ : Measure M) (n : ℕ) {τ : ℝ}
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    (hτ : 0 < τ) (h : M → ℝ)
    (hI : Integrable (fun x => g.inner x (gradientFun g u x) (gradientFun g u x) / u x) μ)
    (hH : Integrable (fun x => u x * g.inner x (gradientFun g h x) (gradientFun g h x)) μ) :
    let f := perelmanPotential n τ u
    Integrable (fun x => u x * g.inner x (gradientFun g f x) (gradientFun g h x)) μ ∧
      |∫ x, u x * g.inner x (gradientFun g f x) (gradientFun g h x) ∂μ| ≤
        Real.sqrt (∫ x, g.inner x (gradientFun g u x) (gradientFun g u x) / u x ∂μ) *
          Real.sqrt (∫ x, u x * g.inner x (gradientFun g h x) (gradientFun g h x) ∂μ) := by
  let f := perelmanPotential n τ u
  apply RicciFlow.Analysis.Integration.Integral.integrable_and_abs_integral_le_of_sq_le_mul
    hI hH
    (Eventually.of_forall fun x => div_nonneg (metric_inner_self_nonneg g x _) (hpos x).le)
    (Eventually.of_forall fun x => mul_nonneg (hpos x).le (metric_inner_self_nonneg g x _))
    ((hu.continuous.measurable.mul (measurable_inner_gradientFun g f h)).aestronglyMeasurable)
  filter_upwards with x
  have he : u x * g.inner x (gradientFun g f x) (gradientFun g h x) =
      -g.inner x (gradientFun g u x) (gradientFun g h x) := by
    dsimp only [f]
    rw [potential_grad g n hu hpos hτ x]
    simp only [map_smul, smul_apply, smul_eq_mul]
    field_simp [(hpos x).ne']
  simp only [Pi.mul_apply]
  rw [he, neg_sq]
  have hc := SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq
    g x (gradientFun g u x) (gradientFun g h x)
  convert hc using 1
  field_simp [(hpos x).ne']

/-- Coarse Fisher and weighted gradient energy give the required square-root
error bound with the exact factor two. -/
theorem mixed_entropy_gradient_coarse_bound
    (g : SmoothRiemannianMetric I M) (μ : Measure M) (n : ℕ) {τ C G : ℝ}
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    (hτ : 0 < τ) (hC : 0 ≤ C) (hG : 0 ≤ G) (h : M → ℝ)
    (hI : Integrable (fun x => g.inner x (gradientFun g u x) (gradientFun g u x) / u x) μ)
    (hH : Integrable (fun x => u x * g.inner x (gradientFun g h x) (gradientFun g h x)) μ)
    (hIb : (∫ x, g.inner x (gradientFun g u x) (gradientFun g u x) / u x ∂μ) ≤ C / τ)
    (hHb : (∫ x, u x * g.inner x (gradientFun g h x) (gradientFun g h x) ∂μ) ≤ G ^ 2) :
    |2 * τ * (∫ x, u x * g.inner x (gradientFun g (perelmanPotential n τ u) x)
      (gradientFun g h x) ∂μ)| ≤ 2 * G * Real.sqrt C * Real.sqrt τ := by
  have hh := (integrable_mixed_entropy_gradient g μ n hu hpos hτ h hI hH).2
  have hsq : Real.sqrt (G ^ 2) = G := Real.sqrt_sq hG
  have hb := hh.trans (mul_le_mul (Real.sqrt_le_sqrt hIb)
    (Real.sqrt_le_sqrt hHb) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [hsq] at hb
  rw [abs_mul, abs_of_pos (mul_pos (by norm_num) hτ)]
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 * τ)).trans_eq
  rw [Real.sqrt_div hC]
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  nth_rw 1 [← Real.sq_sqrt hτ.le]
  field_simp [hs.ne']

end RicciFlow.Analysis.Parabolic
