/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.GradientNorm
import RicciFlow.Geometry.Operator.Gradient.SqrtBound

/-! # Kato estimates for scalar gradients

The regularized gradient length is smooth even at critical points. These
intrinsic estimates allow the kernel L2 Poincare inequality to control
fluctuations of the gradient square.
-/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

/-- The intrinsic differential of the gradient square is controlled by
twice the Hessian norm times the gradient norm, including critical points. -/
theorem sqrt_normGradSq_normGradSq_le
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    Real.sqrt (normGradSqFun g (normGradSqFun g f) x) ≤
      2 * Real.sqrt (normSq0S g x 2 (hessTensorAt g f x)) *
        Real.sqrt (normGradSqFun g f x) := by
  let Q := normGradSqFun g f x
  let Z := normGradSqFun g (normGradSqFun g f) x
  let H := normSq0S g x 2 (hessTensorAt g f x)
  have hZ : 0 ≤ Z := normGradSqFun_nonneg g _ x
  obtain ⟨B, hB⟩ := exists_orthonormal_basis g x
  have ht := abs_apply_le_sqrt_normSq0S g x 2 B hB (hessTensorAt g f x)
    (vec2 (gradientFun g (normGradSqFun g f) x) (gradientFun g f x))
  rw [hessTensorAt_apply] at ht
  simp only [Fin.prod_univ_two, vec2] at ht
  have he : Z = 2 * hessFun g f x (gradientFun g (normGradSqFun g f) x)
      (gradientFun g f x) := inner_gradient_normGradSq_eq_two_hess_apply g hf x _
  have hh : Z ≤ 2 * Real.sqrt H * Real.sqrt Z * Real.sqrt Q := by
    have ha := le_abs_self (hessFun g f x (gradientFun g (normGradSqFun g f) x)
      (gradientFun g f x))
    change |hessFun g f x (gradientFun g (normGradSqFun g f) x) (gradientFun g f x)| ≤
      Real.sqrt H * (Real.sqrt Z * Real.sqrt Q) at ht
    nlinarith only [he, ha, ht]
  change Real.sqrt Z ≤ 2 * Real.sqrt H * Real.sqrt Q
  by_cases hz : Z = 0
  · rw [hz, Real.sqrt_zero]
    positivity
  · have hr : 0 < Real.sqrt Z := Real.sqrt_pos.mpr (lt_of_le_of_ne hZ (Ne.symm hz))
    apply (mul_le_mul_iff_right₀ hr).mp
    nlinarith only [hh, Real.sq_sqrt hZ]

omit [T2Space M] in
/-- The regularized gradient length is smooth without excluding the
critical set of the original function. -/
theorem sqrt_normGradSq_add_const_contMDiff
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {ε : ℝ} (hε : 0 < ε) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => Real.sqrt (normGradSqFun g f x + ε)) := by
  intro x
  have hp : 0 < normGradSqFun g f x + ε := add_pos_of_nonneg_of_pos
    (normGradSqFun_nonneg g f x) hε
  exact (Real.contDiffAt_sqrt hp.ne').contMDiffAt.comp x
    (((normGradSqFun_contMDiff g hf).add contMDiff_const) x)

/-- Regularized Kato inequality for the gradient of a scalar function.
No division by the unregularized gradient norm occurs. -/
theorem normGradSq_sqrt_normGradSq_add_const_le_hessian
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {ε : ℝ} (hε : 0 < ε) (x : M) :
    normGradSqFun g (fun y => Real.sqrt (normGradSqFun g f y + ε)) x ≤
      normSq0S g x 2 (hessTensorAt g f x) := by
  let q := normGradSqFun g f
  let H := normSq0S g x 2 (hessTensorAt g f x)
  have hq : ContMDiff I 𝓘(ℝ) ∞ q := normGradSqFun_contMDiff g hf
  have hqx : 0 ≤ q x := normGradSqFun_nonneg g f x
  have hH : 0 ≤ H := normSq0S_nonneg g x 2 _
  have hp : 0 < q x + ε := add_pos_of_nonneg_of_pos hqx hε
  have hs := sqrt_normGradSqFun_comp g
    ((hq.add contMDiff_const).mdifferentiable (by simp) x)
    (Real.hasDerivAt_sqrt hp.ne').differentiableAt
  simp only [Pi.add_def] at hs
  have hadd : normGradSqFun g (fun y => q y + ε) x = normGradSqFun g q x := by
    change g.inner x (gradientFun g (fun y => q y + ε) x)
      (gradientFun g (fun y => q y + ε) x) =
      g.inner x (gradientFun g q x) (gradientFun g q x)
    rw [gradientFun_add g (hq.mdifferentiable (by simp) x) mdifferentiableAt_const,
      gradientFun_const]
    simp only [add_zero]
  have hbound := sqrt_normGradSq_normGradSq_le g hf x
  have hroot : Real.sqrt (normGradSqFun g (fun y => Real.sqrt (q y + ε)) x) ≤
      Real.sqrt H := by
    rw [hs, (Real.hasDerivAt_sqrt hp.ne').deriv, abs_of_nonneg (by positivity), hadd]
    calc
      _ ≤ (1 / (2 * Real.sqrt (q x + ε))) * (2 * Real.sqrt H * Real.sqrt (q x)) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      _ ≤ (1 / (2 * Real.sqrt (q x + ε))) * (2 * Real.sqrt H * Real.sqrt (q x + ε)) := by
        gcongr
        exact le_add_of_nonneg_right hε.le
      _ = _ := by field_simp [(Real.sqrt_pos.mpr hp).ne']
  have hnonneg := normGradSqFun_nonneg g (fun y => Real.sqrt (q y + ε)) x
  have hh := sq_le_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) |>.mpr hroot
  simpa only [Real.sq_sqrt hnonneg, Real.sq_sqrt hH] using hh

end DifferentialGeometry.Geometry.Operator
