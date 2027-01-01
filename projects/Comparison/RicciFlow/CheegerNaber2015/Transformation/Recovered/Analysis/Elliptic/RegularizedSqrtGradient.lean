/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.RegularizedImprovedKato

/-! Uniform first-derivative control of positive square-root regularizations. -/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A pointwise Kato bound on a smooth nonnegative scalar energy uniformly
bounds the gradient energy of every positive square-root regularization. -/
theorem normGradSqFun_sqrt_pos_add_le_of_energy_bound
    (g : SmoothRiemannianMetric I M) {e : M → ℝ}
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (he0 : ∀ y, 0 ≤ e y)
    {x : M} {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε)
    (hgrad : normGradSqFun g e x ≤ 4 * A * e x) :
    normGradSqFun g (fun y => Real.sqrt (ε + e y)) x ≤ A := by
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
  change normGradSqFun g q x ≤ A
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hqp)).mp
  have hsqx : q x ^ 2 = ε + e x := by simpa only [pow_two] using hsq x
  rw [hnorm] at hgrad
  nlinarith [mul_nonneg hA hε.le]
end DifferentialGeometry
