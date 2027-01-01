/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # Separation of the same initial entropy's upper and lower bounds -/
set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology
namespace RicciFlow.Pseudolocality.Contradiction

/-- The one-cutoff upper estimate has the source's normalized scalar form,
using the same positive gap and the same initial entropy. -/
theorem one_cutoff_upper_le_normalized {c T s beta G : ℝ}
    (hc : 0 ≤ c) (hs : s ≤ T) (hbeta : 0 ≤ beta) (hT : 0 ≤ T) (hG : G ≤ c) :
    -beta * Real.exp (-c * s) + T * G + 1 - Real.exp (-c * T) ≤
      1 + c * T - (1 + beta) * Real.exp (-(c * T)) := by
  have he : Real.exp (-c * T) ≤ Real.exp (-c * s) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hb := mul_le_mul_of_nonneg_left he hbeta
  have hg := mul_le_mul_of_nonneg_left hG hT
  simp only [neg_mul] at *
  nlinarith

/-- The normalized upper bound approaches the fixed strictly negative gap. -/
theorem tendsto_normalized_entropy_upper {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 0))
    (beta : ℝ) :
    Tendsto (fun i => 1 + z i - (1 + beta) * Real.exp (-z i)) atTop (𝓝 (-beta)) := by
  have he := Real.continuous_exp.continuousAt.tendsto.comp hz.neg
  have hh := ((tendsto_const_nhds (x := (1 : ℝ))).add hz).sub
    ((tendsto_const_nhds (x := 1 + beta)).mul he)
  simpa only [Function.comp_def, neg_zero, Real.exp_zero, mul_one, add_zero,
    sub_add_cancel_left] using hh

/-- The original static lower bound approaches zero for the prescribed
isoperimetric defects and selected pole times. No change of test is involved. -/
theorem tendsto_initial_entropy_lower {delta T : ℕ → ℝ}
    (hdelta : Tendsto delta atTop (𝓝 0)) (hT : Tendsto T atTop (𝓝 0)) :
    Tendsto (fun i => Real.log (1 - delta i) - T i) atTop (𝓝 0) := by
  have h1 : Tendsto (fun i => 1 - delta i) atTop (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hdelta
  have hl := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h1
  simpa only [Function.comp_def, Real.log_one, sub_zero] using hl.sub hT

/-- The two eventual source bounds cannot hold for one and the same entropy
sequence when the transferred beta is positive. The thresholds are chosen after
beta, while the original sequence and initial test remain unchanged. -/
theorem not_eventually_initial_entropy_bounds {delta T z W : ℕ → ℝ} {beta : ℝ}
    (hbeta : 0 < beta) (hdelta : Tendsto delta atTop (𝓝 0))
    (hT : Tendsto T atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 0)) :
    ¬ ((∀ᶠ i in atTop, Real.log (1 - delta i) - T i ≤ W i) ∧
      ∀ᶠ i in atTop, W i ≤ 1 + z i - (1 + beta) * Real.exp (-z i)) := by
  intro h
  have hlo := (tendsto_initial_entropy_lower hdelta hT).eventually
    (lt_mem_nhds (show -beta / 3 < (0 : ℝ) by linarith))
  have hup := (tendsto_normalized_entropy_upper hz beta).eventually
    (gt_mem_nhds (show -beta < -(2 * beta) / 3 by linarith))
  obtain ⟨i, hi⟩ := (h.1.and (h.2.and (hlo.and hup))).exists
  linarith [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]

end RicciFlow.Pseudolocality.Contradiction
