/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Curvature.Bochner.GradientLaplacian
import RicciFlow.Analysis.Integration.Integral.SqrtProduct
import DifferentialGeometry.Analysis.Elliptic.Poisson
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import RicciFlow.Geometry.Operator.Gradient.Affine
import Mathlib.MeasureTheory.Integral.Average

/-! # Compact Poincare inequality from positive Ricci curvature

For Ric >= kappa g with kappa > 0, kappa times the centered square integral
is bounded by the gradient energy. This dimension-independent constant is
sufficient for the surface factor in the cylinder residual argument.
-/

set_option autoImplicit false
noncomputable section
open Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Laplacian
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Positive Ricci curvature implies a (nonsharp) Poincare inequality for
smooth mean-zero functions on a compact connected boundaryless manifold.
The proof constructs a smooth Poisson solution, then uses Bochner, Green and
Cauchy--Schwarz. No eigenfunction or caller-supplied spectral gap is assumed. -/
theorem integral_sq_le_gradient_of_ricci_lower_bound_mean_zero
    (g : SmoothRiemannianMetric I M) {κ : ℝ} (hκ : 0 < κ)
    (hRic : ∀ x : M, ∀ X : TangentSpace I x,
      κ * g.inner x X X ≤ ricciTensor g x X X)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hmean : (∫ x, f x ∂riemannianVolumeMeasure I M g) = 0) :
    κ * (∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g) ≤
      ∫ x, normGradSqFun g f x ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  obtain ⟨v, -, hv⟩ := exists_mean_zero_smooth_poisson g (⟨f, hf⟩ : SmoothScalar g) hmean
  let A := ∫ x, normGradSqFun g f x ∂μ
  let B := ∫ x, normGradSqFun g v.toFun x ∂μ
  let Q := ∫ x, f x ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg (normGradSqFun_nonneg g f)
  have hB : 0 ≤ B := integral_nonneg (normGradSqFun_nonneg g v.toFun)
  have hQ : 0 ≤ Q := integral_nonneg (fun x => sq_nonneg (f x))
  have hb : κ * B ≤ Q := by
    have hh := curvature_mul_integral_gradient_le_integral_laplacian_sq g hRic v.smooth
    simpa only [hv] using hh
  have hGf := (normGradSqFun_continuous g hf).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hGv := (normGradSqFun_continuous g v.smooth).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  let c := fun x => g.inner x (gradFun g f x) (gradFun g v.toFun x)
  have hc : Continuous c := TangentBundle.continuous_g_inner_of_smooth_sections g
    (gradG g ⟨f, hf⟩) (gradG g ⟨v.toFun, v.smooth⟩)
  have hcs := (RicciFlow.Analysis.Integration.Integral.integrable_and_abs_integral_le_of_sq_le_mul
    hGf hGv (Filter.Eventually.of_forall (normGradSqFun_nonneg g f))
    (Filter.Eventually.of_forall (normGradSqFun_nonneg g v.toFun)) hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x =>
      SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g x (gradFun g f x)
        (gradFun g v.toFun x))).2
  have hg : (∫ x, c x ∂μ) = -Q := by
    have hh := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
      g hf v.smooth (HasCompactSupport.of_compactSpace _)
    change (∫ x, c x ∂μ) = -(∫ x, f x * ΔG g ⟨v.toFun, v.smooth⟩ x ∂μ) at hh
    simpa only [hv, ← pow_two] using hh
  rw [hg, abs_neg, abs_of_nonneg hQ] at hcs
  change Q ≤ Real.sqrt A * Real.sqrt B at hcs
  have hs : Q ^ 2 ≤ A * B := by
    have hh := (sq_le_sq₀ hQ (mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B))).mpr hcs
    simpa only [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB] using hh
  change κ * Q ≤ A
  rcases eq_or_lt_of_le hQ with hzero | hpos
  · rw [← hzero, mul_zero]
    exact hA
  · apply (mul_le_mul_iff_left₀ hpos).mp
    calc
      (κ * Q) * Q = κ * Q ^ 2 := by ring
      _ ≤ κ * (A * B) := mul_le_mul_of_nonneg_left hs hκ.le
      _ = A * (κ * B) := by ring
      _ ≤ A * Q := mul_le_mul_of_nonneg_left hb hA

/-- The same Poincare inequality with the actual normalized volume average
subtracted. The volume itself need not be a probability measure. -/
theorem integral_centered_sq_le_gradient_of_ricci_lower_bound
    (g : SmoothRiemannianMetric I M) {κ : ℝ} (hκ : 0 < κ)
    (hRic : ∀ x : M, ∀ X : TangentSpace I x,
      κ * g.inner x X X ≤ ricciTensor g x X X)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    let μ := riemannianVolumeMeasure I M g
    κ * (∫ x, (f x - ⨍ y, f y ∂μ) ^ 2 ∂μ) ≤
      ∫ x, normGradSqFun g f x ∂μ := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hh := integral_sq_le_gradient_of_ricci_lower_bound_mean_zero g hκ hRic
    (hf.sub contMDiff_const) (integral_sub_average μ f)
  simpa only [normGradSqFun_sub_const g (hf.mdifferentiable (by simp) _)] using hh

end DifferentialGeometry.Analysis.Laplacian
