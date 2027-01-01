/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.GradientNorm

/-! # Spatial derivative of a gradient pairing

Metric compatibility identifies the derivative of the actual gradient pairing
with two Hessian evaluations. Its squared norm is bounded by the corresponding
Hessian and gradient norms, including critical points and dimension zero.
The exact identity retains the cancellation used in Bamler III,
arXiv:2009.03243v2, `Prop_construction_almost_radial`, `eq_nabyi_nabq_naby`.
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

/-- The directional derivative of a gradient pairing is the sum of the
two Hessians evaluated on that direction and the other gradient. -/
theorem inner_gradient_pairing_eq_hess_apply_add
    (g : SmoothRiemannianMetric I M) {u v : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (x : M) (w : TangentSpace I x) :
    g.inner x
      (gradientFun g (fun z => g.inner z (gradientFun g u z) (gradientFun g v z)) x) w =
        hessFun g u x w (gradientFun g v x) + hessFun g v x w (gradientFun g u x) := by
  have huG := (gradFun_contMDiff_total g hu).mdifferentiable (by simp) x
  have hvG := (gradFun_contMDiff_total g hv).mdifferentiable (by simp) x
  have hh := (LeviCivita_isMetricCompatible g).mvfderiv_inner w huG hvG
  rw [inner_gradientFun]
  calc
    _ = g.inner x ((LeviCivita g).toFun (gradFun g u) x w) (gradFun g v x) +
        g.inner x (gradFun g u x) ((LeviCivita g).toFun (gradFun g v) x w) := hh
    _ = _ := by
      rw [g.symm x (gradFun g u x), ← hessFun_eq_cov_grad g hu,
        ← hessFun_eq_cov_grad g hv]
      rfl

omit [T2Space M] [I.Boundaryless] in
private theorem hess_apply_abs_le (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (x : M) (w z : TangentSpace I x) :
    |hessFun g f x w z| ≤ Real.sqrt (normSq0S g x 2 (hessTensorAt g f x)) *
      (Real.sqrt (g.inner x w w) * Real.sqrt (g.inner x z z)) := by
  obtain ⟨B, hB⟩ := exists_orthonormal_basis g x
  have ht := abs_apply_le_sqrt_normSq0S g x 2 B hB (hessTensorAt g f x) (vec2 w z)
  rw [hessTensorAt_apply] at ht
  simpa [Fin.prod_univ_two, vec2] using ht

private theorem square_bound_of_sqrt_products
    (Z A B C D : ℝ) (hZ : 0 ≤ Z) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hbound : Z ≤ (Real.sqrt A * Real.sqrt D + Real.sqrt B * Real.sqrt C) * Real.sqrt Z) :
    Z ≤ 2 * A * D + 2 * B * C := by
  have hroot : Real.sqrt Z ≤ Real.sqrt A * Real.sqrt D +
      Real.sqrt B * Real.sqrt C := by
    by_cases hz : Z = 0
    · rw [hz, Real.sqrt_zero]
      positivity
    · have hr : 0 < Real.sqrt Z :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne hZ (Ne.symm hz))
      apply (mul_le_mul_iff_right₀ hr).mp
      nlinarith only [hbound, Real.sq_sqrt hZ]
  have hs := (sq_le_sq₀ (Real.sqrt_nonneg Z) (by positivity)).mpr hroot
  have hyoung : (Real.sqrt A * Real.sqrt D + Real.sqrt B * Real.sqrt C) ^ 2 ≤
      2 * (Real.sqrt A * Real.sqrt D) ^ 2 +
        2 * (Real.sqrt B * Real.sqrt C) ^ 2 := by
    nlinarith only [sq_nonneg (Real.sqrt A * Real.sqrt D - Real.sqrt B * Real.sqrt C)]
  have hfinal := hs.trans hyoung
  simpa only [mul_pow, Real.sq_sqrt hZ, Real.sq_sqrt hA, Real.sq_sqrt hB,
    Real.sq_sqrt hC, Real.sq_sqrt hD, mul_assoc] using hfinal

/-- The squared norm of the gradient of a pairing is controlled by the
two Hessian-gradient products, with no nonvanishing assumption. -/
theorem normGradSq_gradient_pairing_le
    (g : SmoothRiemannianMetric I M) {u v : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v) (x : M) :
    normGradSqFun g
      (fun z => g.inner z (gradientFun g u z) (gradientFun g v z)) x ≤
        2 * normSq0S g x 2 (hessTensorAt g u x) * normGradSqFun g v x +
          2 * normSq0S g x 2 (hessTensorAt g v x) * normGradSqFun g u x := by
  let F := fun z => g.inner z (gradientFun g u z) (gradientFun g v z)
  let Z := normGradSqFun g F x
  let Hu := normSq0S g x 2 (hessTensorAt g u x)
  let Hv := normSq0S g x 2 (hessTensorAt g v x)
  let Qu := normGradSqFun g u x
  let Qv := normGradSqFun g v x
  have hZ : 0 ≤ Z := normGradSqFun_nonneg g F x
  have hHu : 0 ≤ Hu := normSq0S_nonneg g x 2 _
  have hHv : 0 ≤ Hv := normSq0S_nonneg g x 2 _
  have hQu : 0 ≤ Qu := normGradSqFun_nonneg g u x
  have hQv : 0 ≤ Qv := normGradSqFun_nonneg g v x
  have htu := hess_apply_abs_le g u x (gradientFun g F x) (gradientFun g v x)
  have htv := hess_apply_abs_le g v x (gradientFun g F x) (gradientFun g u x)
  have he : Z = hessFun g u x (gradientFun g F x) (gradientFun g v x) +
      hessFun g v x (gradientFun g F x) (gradientFun g u x) :=
    inner_gradient_pairing_eq_hess_apply_add g hu hv x _
  have hbound : Z ≤
      (Real.sqrt Hu * Real.sqrt Qv + Real.sqrt Hv * Real.sqrt Qu) * Real.sqrt Z := by
    calc
      Z ≤ |hessFun g u x (gradientFun g F x) (gradientFun g v x)| +
          |hessFun g v x (gradientFun g F x) (gradientFun g u x)| := by
        rw [he]
        exact add_le_add (le_abs_self _) (le_abs_self _)
      _ ≤ Real.sqrt Hu * (Real.sqrt Z * Real.sqrt Qv) +
          Real.sqrt Hv * (Real.sqrt Z * Real.sqrt Qu) := add_le_add htu htv
      _ = _ := by ring
  exact square_bound_of_sqrt_products Z Hu Hv Qu Qv hZ hHu hHv hQu hQv hbound

end DifferentialGeometry.Geometry.Operator
