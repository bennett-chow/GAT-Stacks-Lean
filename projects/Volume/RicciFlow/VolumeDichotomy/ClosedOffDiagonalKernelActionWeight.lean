/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Analysis.Calculus.Deriv.DiagonalSqrtBound
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # The off-diagonal action comparison in a form continuous at zero kernel density -/
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- The square-root integrating factor propagates between two positive ages.
The potential and the energy are allowed either sign. -/
theorem closedPositiveAge_sqrt_action_antitone {a b C : ℝ} (ha : 0 < a)
    (f : ℝ → ℝ) (continuous : ContinuousOn f (Icc a b))
    (diff : ∀ r ∈ Ioo a b, DifferentiableAt ℝ f r)
    (ineq : ∀ r ∈ Ioo a b, 2 * r * deriv f r + f r ≤ C * r) :
    AntitoneOn (fun r => Real.sqrt r * (f r - C * r / 3)) (Icc a b) := by
  let w (r : ℝ) := Real.sqrt r * (f r - C*r/3)
  have hd (r : ℝ) (hr : r ∈ Ioo a b) :
      HasDerivAt w ((2*r*deriv f r + f r-C*r)/(2*Real.sqrt r)) r := by
    have pos := ha.trans hr.1
    have sq := Real.sq_sqrt pos.le
    have ds := Real.hasDerivAt_sqrt pos.ne'
    have h₁ := ds.mul ((diff r hr).hasDerivAt.sub (((hasDerivAt_id r).const_mul C).div_const 3))
    apply h₁.congr_deriv
    simp only [mul_one,Pi.sub_apply,id_eq]
    field_simp [(Real.sqrt_pos.mpr pos).ne']
    rw [sq]
    ring
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (Real.continuous_sqrt.continuousOn.mul
      (continuous.sub (((continuous_const.mul continuous_id).div_const 3).continuousOn)))
  · intro r hr
    exact (hd r (by simpa only [interior_Icc] using hr)).hasDerivWithinAt
  · intro r hr
    have hy : r ∈ Ioo a b := by simpa only [interior_Icc] using hr
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ineq r hy))
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

/-- Exponentiating the action comparison in the kernel variable keeps its
meaning if the limiting two-point kernel vanishes on a chart. -/
def closedOrdinaryKernelActionWeight (n C r k : ℝ) : ℝ :=
  k ^ Real.sqrt r * Real.exp (Real.sqrt r * (n/2 * Real.log (4*Real.pi*r) + C*r/3))

/-- Passing to a limit of positive densities requires only convergence of their
values, including when the limiting density is zero. -/
theorem continuous_closedOrdinaryKernelActionWeight (n C r : ℝ) :
    Continuous (closedOrdinaryKernelActionWeight n C r) := by
  exact (Real.continuous_rpow_const (Real.sqrt_nonneg r)).mul continuous_const

/-- On a positive actual kernel this is the exponential of the negative weighted
potential with its integrated scalar-plus-speed correction. -/
theorem closedOrdinaryKernelActionWeight_eq_exp (n C r : ℝ) {k : ℝ} (hk : 0 < k) :
    closedOrdinaryKernelActionWeight n C r k =
      Real.exp (-(Real.sqrt r * (-Real.log k - n/2 * Real.log (4*Real.pi*r) - C*r/3))) := by
  rw [closedOrdinaryKernelActionWeight,Real.rpow_def_of_pos hk,← Real.exp_add]
  congr 1
  ring

end RicciFlow.VolumeDichotomy
