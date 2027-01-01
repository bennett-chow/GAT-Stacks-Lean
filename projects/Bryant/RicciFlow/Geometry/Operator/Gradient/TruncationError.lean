/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Gradient.ScalarContraction

/-! # Gradient error of a smooth scalar truncation

The exact factor is the square of one minus the derivative. The tail
bound uses a continuous quadratic majorant, avoiding an indicator function.
-/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The difference from a scalar composition has the squared derivative
factor. Only differentiability at the actual evaluation points is used. -/
theorem normGradSqFun_sub_comp_eq
    (g : SmoothRiemannianMetric I M) {φ : ℝ → ℝ} {f : M → ℝ} {x : M}
    (hφ : DifferentiableAt ℝ φ (f x)) (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    normGradSqFun g (fun y => f y - φ (f y)) x =
      (1 - deriv φ (f x)) ^ 2 * normGradSqFun g f x := by
  have hcomp : MDifferentiableAt I 𝓘(ℝ) (fun y => φ (f y)) x :=
    hφ.mdifferentiableAt.comp x hf
  change g.inner x (gradientFun g (fun y => f y - φ (f y)) x)
      (gradientFun g (fun y => f y - φ (f y)) x) =
    (1 - deriv φ (f x)) ^ 2 * g.inner x (gradientFun g f x) (gradientFun g f x)
  rw [gradientFun_sub g hf hcomp, gradientFun_comp g hφ hf]
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
  ring

/-- A truncation with slope in [0,1] and slope one on the inner interval
has gradient error bounded by the original absolute Gram defect plus a
quadratic tail majorant. This pointwise estimate can be integrated against
any positive measure without introducing discontinuous cutoff indicators. -/
theorem normGradSqFun_sub_comp_le_abs_defect_add_sq
    (g : SmoothRiemannianMetric I M) {φ : ℝ → ℝ} {f : M → ℝ} {x : M} {Z : ℝ}
    (hZ : 0 < Z) (hφ : DifferentiableAt ℝ φ (f x))
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hd : deriv φ (f x) ∈ Icc (0 : ℝ) 1)
    (hinner : |f x| < Z / 2 → deriv φ (f x) = 1) :
    normGradSqFun g (fun y => f y - φ (f y)) x ≤
      |normGradSqFun g f x - 1| + 4 * (f x) ^ 2 / Z ^ 2 := by
  rw [normGradSqFun_sub_comp_eq g hφ hf]
  by_cases hx : |f x| < Z / 2
  · rw [hinner hx, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_mul]
    exact add_nonneg (abs_nonneg _) (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (sq_nonneg _))
  have hratio : 1 ≤ 4 * (f x) ^ 2 / Z ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hZ)).mpr
    have hlarge : Z / 2 ≤ |f x| := not_lt.mp hx
    have hsquare := pow_le_pow_left₀ (div_nonneg hZ.le (by norm_num)) hlarge 2
    rw [sq_abs] at hsquare
    nlinarith only [hsquare]
  have hcoef : (1 - deriv φ (f x)) ^ 2 ≤ 1 := by
    nlinarith only [hd.1, hd.2, mul_nonneg hd.1 (sub_nonneg.mpr hd.2)]
  have hle := mul_le_mul_of_nonneg_right hcoef (normGradSqFun_nonneg g f x)
  have habs := le_abs_self (normGradSqFun g f x - 1)
  nlinarith only [hle, habs, hratio]

end DifferentialGeometry.Geometry.Operator
