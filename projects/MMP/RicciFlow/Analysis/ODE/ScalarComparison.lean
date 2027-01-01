/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.EulerIntegral.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Strict scalar comparison through the initial endpoint -/
noncomputable section
open Set
namespace ODEComparison

/-- A genuine scalar differential inequality preserves a strictly positive
initial value for all forward time. Only continuity is needed at the initial
endpoint; the actual derivative inequality is imposed at positive times. -/
theorem pos_on_Ici_of_hasDerivAt_ge_mul {a u du : ℝ → ℝ}
    (ha : Continuous a) (hu : ContinuousOn u (Ici 0)) (hu0 : 0 < u 0)
    (hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt u (du t) t)
    (hi : ∀ t ∈ Ioi (0 : ℝ), a t * u t ≤ du t) :
    ∀ t ∈ Ici (0 : ℝ), 0 < u t := by
  let H := EulerIntegral.primitive 0 a
  have hH (t : ℝ) : HasDerivAt H (a t) t := by
    simpa [H] using EulerIntegral.hasDerivAt_primitive (l := 0) (by norm_num) ha t
  have hHc : Continuous H := continuous_iff_continuousAt.mpr fun t => (hH t).continuousAt
  let v : ℝ → ℝ := fun t => Real.exp (-H t) * u t
  have hv : ContinuousOn v (Ici 0) := (Real.continuous_exp.comp hHc.neg).continuousOn.mul hu
  have hvd (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivAt v (Real.exp (-H t) * (du t - a t * u t)) t := by
    have h := (hH t).neg.exp.mul (hd t ht)
    change HasDerivAt v _ t at h
    convert h using 1
    simp only [Pi.neg_apply]
    ring
  have hm : MonotoneOn v (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Ici 0) hv
    (fun t ht => (hvd t (by simpa only [interior_Ici] using ht)).hasDerivWithinAt)
    (fun t ht => mul_nonneg (Real.exp_pos _).le
      (sub_nonneg.mpr (hi t (by simpa only [interior_Ici] using ht))))
  intro t ht
  have hv0 : 0 < v 0 := mul_pos (Real.exp_pos _) hu0
  have hvt : 0 < v t := hv0.trans_le (hm (by simp) ht ht)
  exact (mul_pos_iff_of_pos_left (Real.exp_pos (-H t))).mp hvt

end ODEComparison
