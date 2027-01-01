/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Cutoff.Profile
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Ring

/-! # Derivatives of the actual smooth distance cutoff profile -/
noncomputable section
open DifferentialGeometry.Analysis.CutoffProfile
namespace RicciFlow.Analysis.Elliptic

/-- First derivative of the actual cutoff profile at an affine argument. -/
theorem affine_cutoff_deriv (a b z : ℝ) :
    deriv (fun t => value (a * t + b)) z = a * deriv value (a * z + b) := by
  have hp := (contDiff.differentiable (by simp) (a * z + b)).hasDerivAt
  have ha : HasDerivAt (fun t : ℝ => a * t + b) a z := by
    simpa only [mul_one, id_eq] using ((hasDerivAt_id z).const_mul a).add_const b
  simpa only [mul_comm, Function.comp_def] using (hp.comp z ha).deriv

/-- Second derivative of the same actual affine cutoff profile. -/
theorem affine_cutoff_second_deriv (a b z : ℝ) :
    deriv (deriv (fun t => value (a * t + b))) z =
      a ^ 2 * deriv (deriv value) (a * z + b) := by
  have hp : Differentiable ℝ (deriv value) :=
    (contDiff.of_le (by norm_num) : ContDiff ℝ 2 value).differentiable_deriv_two
  have ha : HasDerivAt (fun t : ℝ => a * t + b) a z := by
    simpa only [mul_one, id_eq] using ((hasDerivAt_id z).const_mul a).add_const b
  have hh := (((hp (a * z + b)).hasDerivAt.comp z ha).const_mul a).deriv
  rw [show deriv (fun t => value (a * t + b)) =
    (fun t => a * deriv value (a * t + b)) from funext (affine_cutoff_deriv a b)]
  simp only [Function.comp_def] at hh
  rw [hh]
  ring

end RicciFlow.Analysis.Elliptic
