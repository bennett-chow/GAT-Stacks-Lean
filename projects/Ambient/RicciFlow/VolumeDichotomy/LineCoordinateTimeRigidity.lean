/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Fourier heat modes force the canonical line coordinate to be stationary

No time regularity of the unbounded coordinate is assumed. Only genuine time
ODEs for its bounded Fourier heat modes are used.
-/
noncomputable section
open Set
namespace RicciFlow.VolumeDichotomy

/-- The actual Fourier heat-mode ODE implies zero time derivative of the
bounded coordinate mode itself, without differentiating the coordinate. -/
theorem hasDerivAt_cos_of_fourier_mode_ode (b : ℝ → ℝ) (k a t : ℝ)
    (hd : HasDerivAt (fun r => Real.exp (-k ^ 2 * r) * Real.cos (k * (b r - a)))
      (-k ^ 2 * (Real.exp (-k ^ 2 * t) * Real.cos (k * (b t - a)))) t) :
    HasDerivAt (fun r => Real.cos (k * (b r - a))) 0 t := by
  have he := (hasDerivAt_id t).const_mul (k ^ 2)
  have hp := he.exp.mul hd
  have hf : (fun r => Real.exp (k ^ 2 * r) *
      (Real.exp (-k ^ 2 * r) * Real.cos (k * (b r - a)))) =
      (fun r => Real.cos (k * (b r - a))) := by
    funext r
    rw [← mul_assoc, ← Real.exp_add]
    have hzero : k ^ 2 * r + -k ^ 2 * r = 0 := by ring
    rw [hzero,Real.exp_zero,one_mul]
  change HasDerivAt (fun r => Real.exp (k ^ 2 * r) *
    (Real.exp (-k ^ 2 * r) * Real.cos (k * (b r - a)))) _ t at hp
  rw [hf] at hp
  convert hp using 1; ring

/-- All bounded Fourier modes satisfying their genuine heat-mode time ODE
force the actual real line coordinate to agree at any two times in a connected
open interval. This requires no continuity or boundedness premise on b. -/
theorem lineCoordinate_eq_of_fourier_mode_odes
    (b : ℝ → ℝ) {J : Set ℝ} (hJ : IsOpen J) (hconn : IsPreconnected J)
    (hd : ∀ k a t, t ∈ J →
      HasDerivAt (fun r => Real.exp (-k ^ 2 * r) * Real.cos (k * (b r - a)))
        (-k ^ 2 * (Real.exp (-k ^ 2 * t) * Real.cos (k * (b t - a)))) t)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) : b s = b t := by
  have hconst (k a : ℝ) : Real.cos (k * (b s - a)) = Real.cos (k * (b t - a)) := by
    have hz (r : ℝ) (hr : r ∈ J) := hasDerivAt_cos_of_fourier_mode_ode b k a r (hd k a r hr)
    exact hJ.is_const_of_deriv_eq_zero hconn
      (fun r hr => (hz r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hz r hr).deriv) hs ht
  by_contra hne
  have hdiff : b t - b s ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hcos : Real.cos 1 = 1 := by
    have h := hconst (b t - b s)⁻¹ (b s)
    simpa only [sub_self,mul_zero,Real.cos_zero,inv_mul_cancel₀ hdiff] using h.symm
  have hbad := (Real.cos_eq_one_iff_of_lt_of_lt
    (by nlinarith [Real.pi_gt_three] : -(2 * Real.pi) < (1 : ℝ))
    (by nlinarith [Real.pi_gt_three] : (1 : ℝ) < 2 * Real.pi)).mp hcos
  norm_num at hbad
end RicciFlow.VolumeDichotomy
