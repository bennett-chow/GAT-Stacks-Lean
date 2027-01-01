/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The exact square-root integrating factor for the diagonal potential bound -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.Analysis.Calculus

/-- The one-sided zero boundary condition and exact scalar differential
inequality imply the coefficient one third, even for a negative scalar bound.
The final time is included by continuity; no future extension is required. -/
theorem diagonal_sqrt_potential_bound
    {T C : ℝ} (f f' : ℝ → ℝ)
    (hf : ContinuousOn f (Ioc 0 T))
    (hdf : ∀ t ∈ Ioo 0 T, HasDerivAt f (f' t) t)
    (hineq : ∀ t ∈ Ioo 0 T, 2 * t * f' t + f t ≤ C * t)
    (hzero : Tendsto (fun t => Real.sqrt t * f t) (𝓝[>] 0) (𝓝 0)) :
    ∀ t ∈ Ioc 0 T, f t ≤ C * t / 3 := by
  let w := fun t => Real.sqrt t * f t - C / 3 * t * Real.sqrt t
  have hw (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt w ((2 * t * f' t + f t - C * t) / (2 * Real.sqrt t)) t := by
    have hs := Real.hasDerivAt_sqrt (ne_of_gt ht.1)
    have hh : HasDerivAt w
        (1 / (2 * Real.sqrt t) * f t + Real.sqrt t * f' t -
          (C / 3 * Real.sqrt t + C / 3 * t * (1 / (2 * Real.sqrt t)))) t := by
      have hd := (hs.mul (hdf t ht)).sub (((hasDerivAt_id t).const_mul (C / 3)).mul hs)
      change HasDerivAt w
        (1 / (2 * Real.sqrt t) * f t + Real.sqrt t * f' t -
          (C / 3 * 1 * Real.sqrt t + C / 3 * t * (1 / (2 * Real.sqrt t)))) t at hd
      simpa only [mul_one] using hd
    have hsq := Real.sq_sqrt ht.1.le
    have hs0 := ne_of_gt (Real.sqrt_pos.mpr ht.1)
    convert hh using 1
    field_simp [hs0]
    nlinarith [congrArg (fun z => C * z) hsq, congrArg (fun z => f' t * z) hsq]
  have hmono : AntitoneOn w (Ioc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 T)
      ((Real.continuous_sqrt.continuousOn.mul hf).sub
        (((continuous_const.mul continuous_id).mul Real.continuous_sqrt).continuousOn))
    · intro t ht
      exact (hw t (by simpa only [interior_Ioc] using ht)).hasDerivWithinAt
    · intro t ht
      have ht' : t ∈ Ioo 0 T := by simpa only [interior_Ioc] using ht
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hineq t ht'))
        (mul_nonneg (by norm_num) (Real.sqrt_nonneg t))
  have hc : Tendsto (fun t : ℝ => C / 3 * t * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => C / 3 * t * Real.sqrt t) :=
      (continuous_const.mul continuous_id).mul Real.continuous_sqrt
    have hh := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using hh
  have hw0 : Tendsto w (𝓝[>] 0) (𝓝 0) := by simpa only [sub_zero] using hzero.sub hc
  intro t ht
  have hle : w t ≤ 0 := by
    apply ge_of_tendsto hw0
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.1)] with s hs hst
    exact hmono ⟨hs, hst.le.trans ht.2⟩ ht hst.le
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
  dsimp [w] at hle
  nlinarith

end RicciFlow.Analysis.Calculus
