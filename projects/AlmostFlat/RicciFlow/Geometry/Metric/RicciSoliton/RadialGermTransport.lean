/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.RadialLocalModel

/-! # Actual radial germs and squared-radius residuals -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace DifferentialGeometry.Geometry
open Riemannian

/-- Actual first and second derivatives of the squared-radius potential. -/
theorem actual_squared_potential_derivatives {B : ℝ → ℝ} (hB : ContDiff ℝ ∞ B) (r : ℝ) :
    deriv (fun t => B (t ^ 2)) r = 2 * r * deriv B (r ^ 2) ∧
      deriv (deriv (fun t => B (t ^ 2))) r =
        2 * deriv B (r ^ 2) + 4 * r ^ 2 * deriv (deriv B) (r ^ 2) := by
  have hd (t : ℝ) : HasDerivAt (fun u => B (u ^ 2)) (2 * t * deriv B (t ^ 2)) t := by
    convert ((hB.differentiable (by simp) (t ^ 2)).hasDerivAt.comp
      (h := fun u : ℝ => u ^ 2) t ((hasDerivAt_id t).pow 2)) using 1
    · rfl
    · simp only [id_eq, Nat.reduceSub, pow_one, mul_one]
      ring
  have he : deriv (fun t => B (t ^ 2)) = fun t => 2 * t * deriv B (t ^ 2) :=
    funext fun t => (hd t).deriv
  have hb := ((hB.deriv' (n := ∞)).differentiable (by simp) (r ^ 2)).hasDerivAt.comp
    (h := fun u : ℝ => u ^ 2) r ((hasDerivAt_id r).pow 2)
  have h2 := (((hasDerivAt_id r).const_mul 2).mul hb).deriv
  refine ⟨(hd r).deriv, ?_⟩
  rw [he]
  convert h2 using 1
  · rfl
  · simp only [Function.comp_apply, id_eq, Nat.reduceSub, pow_one, mul_one]
    ring

/-- The literal squared-radius tail formulas give genuine radial function germs,
with square-root inversion justified on a positive neighborhood. -/
theorem tail_formulas_give_radial_germs {A B W f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hA : A =ᶠ[𝓝 (r ^ 2)] fun s => W (Real.sqrt s) / Real.sqrt s)
    (hB : B =ᶠ[𝓝 (r ^ 2)] fun s => f (Real.sqrt s)) :
    radialProfileWarping A =ᶠ[𝓝 r] W ∧ (fun t => B (t ^ 2)) =ᶠ[𝓝 r] f := by
  have ht : Tendsto (fun t : ℝ => t ^ 2) (𝓝 r) (𝓝 (r ^ 2)) :=
    (continuous_id.pow 2).continuousAt
  constructor
  · filter_upwards [hA.comp_tendsto ht, Ioi_mem_nhds hr] with t he hp
    change 0 < t at hp
    change t * A (t ^ 2) = W t
    dsimp only [Function.comp_apply] at he
    rw [he, Real.sqrt_sq hp.le]
    field_simp
  · filter_upwards [hB.comp_tendsto ht, Ioi_mem_nhds hr] with t he hp
    change 0 < t at hp
    simpa only [Function.comp_apply, Real.sqrt_sq hp.le] using he

/-- Real radial equations transfer through actual neighborhood equalities to
both literal squared-radius residuals. No formal replacement derivative is assumed. -/
theorem residuals_from_actual_radial_germs {A B W f : ℝ → ℝ} {r : ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hr : 0 < r)
    (hw : radialProfileWarping A =ᶠ[𝓝 r] W)
    (hf : (fun t => B (t ^ 2)) =ᶠ[𝓝 r] f) (hW : W r ≠ 0)
    (hR : deriv (deriv f) r = 2 * deriv (deriv W) r / W r)
    (hT : 1 - deriv W r ^ 2 - W r * deriv (deriv W) r +
      W r * deriv W r * deriv f r = 0) :
    radialSteadyRadialResidual A B (r ^ 2) = 0 ∧
      radialSteadyTangentialResidual A B (r ^ 2) = 0 := by
  obtain ⟨hp, hpp⟩ := actual_squared_potential_derivatives hB r
  have hw0 := hw.eq_of_nhds
  have hw1 := hw.deriv_eq
  have hw2 := hw.deriv.deriv_eq
  rw [deriv_radialProfileWarping hA] at hw1
  rw [deriv_deriv_radialProfileWarping hA] at hw2
  have hf1 := hf.deriv_eq
  have hf2 := hf.deriv.deriv_eq
  rw [hp] at hf1
  rw [hpp] at hf2
  have hRR : W r * deriv (deriv f) r - 2 * deriv (deriv W) r = 0 := by
    rw [hR]
    field_simp
    ring
  rw [← hw0, ← hw2, ← hf2] at hRR
  rw [← hw0, ← hw1, ← hw2, ← hf1] at hT
  dsimp only [radialProfileWarping, radialProfileSlope] at hRR hT
  constructor
  · have hmul : 2 * r * radialSteadyRadialResidual A B (r ^ 2) = 0 := by
      dsimp only [radialSteadyRadialResidual]
      linear_combination hRR
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) (ne_of_gt hr))
  · dsimp only [radialSteadyTangentialResidual]
    linear_combination hT

end DifferentialGeometry.Geometry
