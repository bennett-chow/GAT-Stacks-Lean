/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring
/-! Unelaborated proof candidates for the exact moving bilinear product rule. -/
noncomputable section
open Filter
open scoped Topology
namespace Pro.MovingHodge
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- The coefficient derivative is separate from both path derivatives. -/
theorem moving_bilinear_derivative
    (M : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (dM : V →L[ℝ] V →L[ℝ] ℝ)
    (u v : ℝ → V) (du dv : V) (t : ℝ)
    (hM : HasDerivAt M dM t) (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t) :
    HasDerivAt (fun r => M r (u r) (v r))
      (dM (u t) (v t) + M t du (v t) + M t (u t) dv) t := by
  simpa only [add_apply] using (hM.clm_apply hu).clm_apply hv
/-- The finite ODE gives energy with the actual mass derivative, not a fixed mass. -/
theorem galerkin_energy_derivative
    (M B : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (dM : V →L[ℝ] V →L[ℝ] ℝ)
    (u : ℝ → V) (du : V) (t : ℝ)
    (hM : HasDerivAt M dM t) (hu : HasDerivAt u du t)
    (hsym : ∀ v w, M t v w = M t w v)
    (hode : ∀ v, M t du v + B t (u t) v = 0) :
    HasDerivAt (fun r => M r (u r) (u r))
      (dM (u t) (u t) - 2 * B t (u t) (u t)) t := by
  apply (moving_bilinear_derivative M dM u u du du t hM hu hu).congr_deriv
  rw [hsym (u t) du]
  have h := hode (u t)
  linarith
/-- Reversing the clock reverses the coefficient derivative. -/
theorem reversed_mass_derivative
    (M : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (dM : V →L[ℝ] V →L[ℝ] ℝ)
    (c τ : ℝ) (hM : HasDerivAt M dM (c - τ)) :
    HasDerivAt (fun q => M (c - q)) (-dM) τ := by
  have hclock : HasDerivAt (fun q : ℝ => c - q) (-1) τ :=
    HasDerivAt.const_sub c (hasDerivAt_id τ)
  simpa only [Function.comp_def, neg_one_smul] using hM.scomp τ hclock
end Pro.MovingHodge
