/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Gradient.LipschitzBound
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-!
# Square-root gradient bounds

These lemmas implement the square-root logarithm transformation in Bamler III,
`eq_nab_v_v_C_5`--`eq_nab_w_C_5`. Positivity is explicit, so the square root
is smooth and its derivative is never evaluated at its singular point.
-/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The intrinsic gradient norm obeys the ordinary scalar chain rule. -/
theorem sqrt_normGradSqFun_comp (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {φ : ℝ → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hφ : DifferentiableAt ℝ φ (f x)) :
    Real.sqrt (normGradSqFun g (fun y ↦ φ (f y)) x) =
      |deriv φ (f x)| * Real.sqrt (normGradSqFun g f x) := by
  change Real.sqrt (g.inner x (gradientFun g (fun y ↦ φ (f y)) x)
    (gradientFun g (fun y ↦ φ (f y)) x)) =
    |deriv φ (f x)| * Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x))
  rw [gradientFun_comp g hφ hf]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [show deriv φ (f x) * (deriv φ (f x) *
    g.inner x (gradientFun g f x) (gradientFun g f x)) =
      (deriv φ (f x)) ^ 2 * g.inner x (gradientFun g f x) (gradientFun g f x) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- A gradient bound proportional to the square root gives a uniform
Lipschitz bound for that square root in the actual Riemannian distance. -/
theorem lipschitz_sqrt_of_gradient_norm_le
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfpos : ∀ x, 0 < f x)
    (L : ℝ≥0)
    (hgrad : ∀ x, Real.sqrt (normGradSqFun g f x) ≤
      2 * (L : ℝ) * Real.sqrt (f x)) :
    ∀ x y, edist (Real.sqrt (f x)) (Real.sqrt (f y)) ≤
      (L : ℝ≥0∞) * riemannianEDistOf g x y := by
  have hsmooth : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Real.sqrt (f x)) := fun x ↦
    (Real.contDiffAt_sqrt (hfpos x).ne').contMDiffAt.comp x (hf x)
  apply Riemannian.lip_of_grad_norm_le g hg hsmooth
  intro x
  change Real.sqrt (normGradSqFun g (fun y ↦ Real.sqrt (f y)) x) ≤ _
  rw [sqrt_normGradSqFun_comp g (hf.mdifferentiable (by simp) x)
    (Real.hasDerivAt_sqrt (hfpos x).ne').differentiableAt,
    (Real.hasDerivAt_sqrt (hfpos x).ne').deriv,
    abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.sqrt (f x)))]
  calc
    _ ≤ (1 / (2 * Real.sqrt (f x))) * (2 * (L : ℝ) * Real.sqrt (f x)) :=
      mul_le_mul_of_nonneg_left (hgrad x) (by positivity)
    _ = L := by field_simp [(Real.sqrt_pos.mpr (hfpos x)).ne']

/-- Subtracting two smooth functions from a constant and then taking a square
root converts a logarithmic gradient estimate into a metric Lipschitz estimate.
The lower bound one absorbs the bounded second gradient without a singularity. -/
theorem lipschitz_sqrt_const_sub_add
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (B : ℝ) (a b : ℝ≥0) (hpos : ∀ x, 1 ≤ B - (f x + h x))
    (hfgrad : ∀ x, Real.sqrt (normGradSqFun g f x) ≤
      (a : ℝ) * Real.sqrt (B - (f x + h x)))
    (hhgrad : ∀ x, Real.sqrt (normGradSqFun g h x) ≤ b) :
    ∀ x y, edist (Real.sqrt (B - (f x + h x)))
      (Real.sqrt (B - (f y + h y))) ≤
      (((a + b) / 2 : ℝ≥0) : ℝ≥0∞) * riemannianEDistOf g x y := by
  apply lipschitz_sqrt_of_gradient_norm_le g hg (contMDiff_const.sub (hf.add hh))
    (fun x ↦ lt_of_lt_of_le zero_lt_one (hpos x)) ((a + b) / 2)
  intro x
  have hroot : 1 ≤ Real.sqrt (B - (f x + h x)) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hpos x)
  have hsum := g.gNorm_add_le x (gradientFun g f x) (gradientFun g h x)
  have hdx := (hf.mdifferentiable (by simp) x)
  have hdh := (hh.mdifferentiable (by simp) x)
  change Real.sqrt (g.inner x (gradientFun g (fun y ↦ B - (f y + h y)) x)
    (gradientFun g (fun y ↦ B - (f y + h y)) x)) ≤ _
  rw [gradientFun_sub g (f := fun _ ↦ B) (h := fun y ↦ f y + h y)
    mdifferentiableAt_const (hdx.add hdh),
    gradientFun_const, zero_sub, gradientFun_add g hdx hdh]
  simp only [map_neg, neg_apply, neg_neg]
  have hle := hsum.trans (add_le_add (hfgrad x) (hhgrad x))
  have hb : (b : ℝ) ≤ (b : ℝ) * Real.sqrt (B - (f x + h x)) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hroot (NNReal.coe_nonneg b)
  push_cast
  simp only [Pi.add_apply]
  nlinarith only [hle, hb]

end DifferentialGeometry.Geometry.Operator
