/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Exponential comparison requiring derivatives only in the interval interior. -/

noncomputable section
open Set

namespace RicciFlow.Analysis

/-- An integrating factor makes a scalar differential subsolution antitone.
Only continuity is required at the two endpoints. -/
theorem antitoneOn_exp_mul_of_deriv_le
    {f : ℝ → ℝ} {a b C : ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : DifferentiableOn ℝ f (Ioo a b))
    (hbound : ∀ r ∈ Ioo a b, deriv f r ≤ C * f r) :
    AntitoneOn (fun r => Real.exp (-C * r) * f r) (Icc a b) := by
  have hder (r : ℝ) (hr : r ∈ Ioo a b) :
      HasDerivAt (fun u => Real.exp (-C * u) * f u)
        (Real.exp (-C * r) * (deriv f r - C * f r)) r := by
    apply ((((hasDerivAt_id r).const_mul (-C)).exp).mul
      ((hd r hr).differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt).congr_deriv
    dsimp only [id_eq]
    ring
  apply antitoneOn_of_deriv_nonpos (f := fun r => Real.exp (-C * r) * f r)
    (convex_Icc a b)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hc)
  · rw [interior_Icc]
    exact fun r hr => (hder r hr).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro r hr
    rw [(hder r hr).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hbound r hr))

/-- Scalar Gronwall comparison with no derivative requirement at the endpoints. -/
theorem le_exp_mul_of_deriv_le
    {f : ℝ → ℝ} {a b C : ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : DifferentiableOn ℝ f (Ioo a b))
    (hbound : ∀ r ∈ Ioo a b, deriv f r ≤ C * f r)
    {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
    f v ≤ Real.exp (C * (v - u)) * f u := by
  have h := (antitoneOn_exp_mul_of_deriv_le hc hd hbound) hu hv huv
  have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (C * v)).le
  have he : Real.exp (C * v) * Real.exp (-C * v) = 1 := by
    rw [← Real.exp_add, show C * v + -C * v = 0 by ring, Real.exp_zero]
  have he' : Real.exp (C * v) * Real.exp (-C * u) = Real.exp (C * (v - u)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simpa only [← mul_assoc, he, he', one_mul] using h'

end RicciFlow.Analysis
