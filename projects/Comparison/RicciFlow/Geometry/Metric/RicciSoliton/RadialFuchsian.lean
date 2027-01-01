/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RadialProfileGerms
import RicciFlow.Geometry.Metric.RicciSoliton.RadialProfileEquations

/-! # Exact Fuchsian substitution for radial steady soliton profiles

These identities use the actual derivatives of the input functions. They turn
both original residual equations into a first-order system away from zero.
They do not assert existence for the resulting singular initial value problem.
-/

noncomputable section
namespace DifferentialGeometry.Geometry
open Riemannian

/-- The momentum variable `z = 2s A B'` in squared radial coordinates. -/
def radialSolitonMomentum (A B : ℝ → ℝ) (s : ℝ) : ℝ :=
  2 * s * A s * deriv B s

/-- Actual derivative of the momentum under point-local regularity. -/
theorem hasDerivAt_radialSolitonMomentum {A B : ℝ → ℝ} {s : ℝ}
    (hA : DifferentiableAt ℝ A s) (hB : ContDiffAt ℝ 2 B s) :
    HasDerivAt (radialSolitonMomentum A B)
      (2 * A s * deriv B s + 2 * s * deriv A s * deriv B s +
        2 * s * A s * deriv (deriv B) s) s := by
  have h2 := ((hB.derivWithin (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasDerivAt
  have hd := (((hasDerivAt_const s (2 : ℝ)).mul (hasDerivAt_id s)).mul
    hA.hasDerivAt).mul h2
  change HasDerivAt (radialSolitonMomentum A B)
    (((0 * s + 2 * 1) * A s + 2 * s * deriv A s) * deriv B s +
      2 * s * A s * deriv (deriv B) s) s at hd
  convert hd using 1
  ring

/-- The two cleared Fuchsian residuals are exact combinations of the original
steady soliton equations, including at zero. -/
theorem radialSteadyFuchsian_residual_identities {A B : ℝ → ℝ} {s : ℝ}
    (hA : ContDiffAt ℝ 2 A s) (hB : ContDiffAt ℝ 2 B s) :
    A s * (2 * s * deriv (radialProfileSlope A) s) -
        (1 - radialProfileSlope A s ^ 2 +
          radialProfileSlope A s * radialSolitonMomentum A B s) =
      -radialSteadyTangentialResidual A B s ∧
    A s * (2 * s * deriv (radialSolitonMomentum A B) s) -
        (2 - 2 * radialProfileSlope A s ^ 2 +
          3 * radialProfileSlope A s * radialSolitonMomentum A B s) =
      2 * s * A s * radialSteadyRadialResidual A B s -
        2 * radialSteadyTangentialResidual A B s := by
  rw [(hasDerivAt_radialProfileSlope hA).deriv,
    (hasDerivAt_radialSolitonMomentum (hA.differentiableAt (by norm_num)) hB).deriv]
  simp only [radialProfileSlope, radialSolitonMomentum, radialSteadyRadialResidual,
    radialSteadyTangentialResidual]
  constructor <;> ring

/-- Away from the singular origin and zeros of A, the actual second-order
steady equations are equivalent to the substituted first-order Fuchsian system. -/
theorem radialSteadyResiduals_eq_zero_iff_fuchsian {A B : ℝ → ℝ} {s : ℝ}
    (hA : ContDiffAt ℝ 2 A s) (hB : ContDiffAt ℝ 2 B s)
    (hs : s ≠ 0) (hne : A s ≠ 0) :
    (radialSteadyRadialResidual A B s = 0 ∧
      radialSteadyTangentialResidual A B s = 0) ↔
    (2 * s * deriv A s = radialProfileSlope A s - A s ∧
      2 * s * deriv (radialProfileSlope A) s =
        (1 - radialProfileSlope A s ^ 2 +
          radialProfileSlope A s * radialSolitonMomentum A B s) / A s ∧
      2 * s * deriv (radialSolitonMomentum A B) s =
        (2 - 2 * radialProfileSlope A s ^ 2 +
          3 * radialProfileSlope A s * radialSolitonMomentum A B s) / A s) := by
  obtain ⟨hr, hz⟩ := radialSteadyFuchsian_residual_identities hA hB
  constructor
  · rintro ⟨he1, he2⟩
    refine ⟨by simp [radialProfileSlope], ?_, ?_⟩
    · apply (eq_div_iff hne).2
      rw [he2] at hr
      linear_combination hr
    · apply (eq_div_iff hne).2
      rw [he1, he2] at hz
      linear_combination hz
  · rintro ⟨_, hc, hm⟩
    have hc' := (eq_div_iff hne).1 hc
    have hm' := (eq_div_iff hne).1 hm
    have he2 : radialSteadyTangentialResidual A B s = 0 := by
      linear_combination hr - hc'
    have he1 : 2 * s * A s * radialSteadyRadialResidual A B s = 0 := by
      linear_combination hm' - hz + 2 * he2
    exact ⟨(mul_eq_zero.mp he1).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hs)
      hne), he2⟩

end DifferentialGeometry.Geometry
