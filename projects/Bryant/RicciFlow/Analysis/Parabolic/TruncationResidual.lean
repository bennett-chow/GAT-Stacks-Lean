/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.HeatResidualComposition

/-! # The heat residual of a smooth truncation

A continuous quadratic majorant controls the second-derivative term.
No measure, flow equation or discontinuous tail indicator is needed.
-/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Parabolic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A scalar contraction whose second derivative vanishes on the inner
interval has heat residual bounded by the original residual and a
continuous gradient-defect and quadratic-tail majorant. Derivatives in
time are taken within the supplied domain, including its endpoints. -/
theorem abs_heat_residualWithin_comp_le
    (g : SmoothRiemannianMetric I M) (u : ℝ → M → ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) {J : Set ℝ} {t Z C : ℝ} (x : M)
    (hJ : UniqueDiffWithinAt ℝ J t) (hu : ContMDiff I 𝓘(ℝ) 2 (u t))
    (ht : DifferentiableWithinAt ℝ (fun r => u r x) J t)
    (hZ : 0 < Z) (hd : |deriv φ (u t x)| ≤ 1)
    (hsecond : |deriv (deriv φ) (u t x)| ≤ C / Z)
    (hinner : |u t x| < Z / 2 → deriv (deriv φ) (u t x) = 0) :
    |derivWithin (fun r => φ (u r x)) J t -
        laplacian (LeviCivita g) g (fun y => φ (u t y)) x| ≤
      |derivWithin (fun r => u r x) J t - laplacian (LeviCivita g) g (u t) x| +
        (C / Z) * (|normGradSqFun g (u t) x - 1| + 4 * (u t x) ^ 2 / Z ^ 2) := by
  let G := normGradSqFun g (u t) x
  have hG : 0 ≤ G := normGradSqFun_nonneg g (u t) x
  have hC : 0 ≤ C / Z := (abs_nonneg _).trans hsecond
  have htail : |deriv (deriv φ) (u t x)| * G ≤
      (C / Z) * (|G - 1| + 4 * (u t x) ^ 2 / Z ^ 2) := by
    by_cases hx : |u t x| < Z / 2
    · rw [hinner hx, abs_zero, zero_mul]
      exact mul_nonneg hC (add_nonneg (abs_nonneg _)
        (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)))
    have hratio : 1 ≤ 4 * (u t x) ^ 2 / Z ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hZ)).mpr
      have hsquare := pow_le_pow_left₀ (div_nonneg hZ.le (by norm_num)) (not_lt.mp hx) 2
      rw [sq_abs] at hsquare
      nlinarith only [hsquare]
    have hmajor : G ≤ |G - 1| + 4 * (u t x) ^ 2 / Z ^ 2 := by
      have hh := le_abs_self (G - 1)
      linarith only [hh, hratio]
    exact (mul_le_mul_of_nonneg_right hsecond hG).trans
      (mul_le_mul_of_nonneg_left hmajor hC)
  rw [heat_residualWithin_comp g u hφ x hJ hu ht]
  calc
    _ ≤ |deriv φ (u t x) * (derivWithin (fun r => u r x) J t -
          laplacian (LeviCivita g) g (u t) x)| +
        |deriv (deriv φ) (u t x) * G| := abs_sub _ _
    _ = |deriv φ (u t x)| * |derivWithin (fun r => u r x) J t -
          laplacian (LeviCivita g) g (u t) x| +
        |deriv (deriv φ) (u t x)| * G := by rw [abs_mul, abs_mul, abs_of_nonneg hG]
    _ ≤ _ := add_le_add
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hd (abs_nonneg _)) htail

end RicciFlow.Analysis.Parabolic
