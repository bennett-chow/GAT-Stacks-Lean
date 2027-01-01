/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.RegularizedImprovedKato

/-! Regularized square-root lower bounds from Bochner and ordinary Kato bounds. -/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A nonnegative smooth energy with Bochner and Kato bounds has uniformly
bounded-below positive square-root regularizations, including at zero energy. -/
theorem laplacian_sqrt_pos_add_ge_of_sqrt_energy_bound
    (g : SmoothRiemannianMetric I M) {e : M → ℝ}
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (he0 : ∀ y, 0 ≤ e y)
    {x : M} {A b ε : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b) (hε : 0 < ε)
    (hΔ : 2 * A - 2 * b * Real.sqrt (e x) ≤ laplacian (LeviCivita g) g e x)
    (hgrad : normGradSqFun g e x ≤ 4 * A * e x) :
    -b ≤ laplacian (LeviCivita g) g (fun y => Real.sqrt (ε + e y)) x := by
  let q := fun y => Real.sqrt (ε + e y)
  have hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q := contMDiff_sqrt_pos_add e he he0 hε
  have hqp : 0 < q x := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hε (he0 x))
  have hsq (y : M) : q y * q y = ε + e y :=
    Real.mul_self_sqrt (add_nonneg hε.le (he0 y))
  have hfun : (fun y => q y * q y) = (fun y => ε + e y) := funext hsq
  have hge : gradientFun g e x = (2 * q x) • gradientFun g q x := by
    have h := gradientFun_mul_self g (hq.mdifferentiableAt (by simp) (x := x))
    rw [hfun, gradientFun_add g mdifferentiableAt_const (he.mdifferentiableAt (by simp)),
      gradientFun_const, zero_add] at h
    exact h
  have hnorm : normGradSqFun g e x = (2 * q x) ^ 2 * normGradSqFun g q x := by
    simp only [normGradSqFun_def, ← gradient_eq_gradFun, hge]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hqnorm : normGradSqFun g q x ≤ A := by
    rw [hnorm] at hgrad
    have hsqx : q x ^ 2 = ε + e x := by simpa only [pow_two] using hsq x
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hqp)).mp
    nlinarith [mul_nonneg hA hε.le]
  have hprod := laplacian_mul_at (LeviCivita g) g
    (Eventually.of_forall (hq.mdifferentiable (by simp)))
    (Eventually.of_forall (hq.mdifferentiable (by simp)))
    ((gradientFun_contMDiffAt g hq.contMDiffAt).mdifferentiableAt (by simp))
    ((gradientFun_contMDiffAt g hq.contMDiffAt).mdifferentiableAt (by simp)) (x := x)
  rw [hfun, laplacian_add_const (LeviCivita g) g ε
    (Eventually.of_forall (he.mdifferentiable (by simp)))
    ((gradientFun_contMDiffAt g he.contMDiffAt).mdifferentiableAt (by simp))] at hprod
  change laplacian (LeviCivita g) g e x = q x * laplacian (LeviCivita g) g q x +
    q x * laplacian (LeviCivita g) g q x + 2 * normGradSqFun g q x at hprod
  have hle : Real.sqrt (e x) ≤ q x := Real.sqrt_le_sqrt (by linarith only [hε])
  have hbq := mul_le_mul_of_nonneg_left hle hb
  change -b ≤ laplacian (LeviCivita g) g q x
  apply (mul_le_mul_iff_left₀ hqp).mp
  nlinarith only [hΔ, hprod, hqnorm, hbq]
end DifferentialGeometry
