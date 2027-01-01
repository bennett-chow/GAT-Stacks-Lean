/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! # Logarithmic mean-value selection of an interior scale

Continuity at both endpoints and the genuine interior derivative suffice.
No positive lower bound on the budget is required.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
open Set
open scoped Topology
namespace RicciFlow.Analysis.Calculus
/-- Logarithmic mean value selects a strictly interior scale, including zero budgets. -/
theorem exists_logarithmic_good_scale {d p : ℝ → ℝ} {θ T δ : ℝ}
    (hT : 0 < T) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hc : ContinuousOn d (Icc (θ * T) T))
    (hd : ∀ τ ∈ Ioo (θ * T) T, HasDerivAt d (p τ / τ) τ)
    (hmono : MonotoneOn d (Icc (θ * T) T))
    (hn : 0 ≤ d (θ * T)) (hδ : d T ≤ δ) :
    (∀ τ ∈ Icc (θ * T) T, d τ ≤ δ) ∧
    ∃ τ ∈ Ioo (θ * T) T, 0 ≤ p τ ∧ p τ ≤ δ / Real.log (θ⁻¹) := by
  have hlow : 0 < θ * T := mul_pos hθ hT
  have hlt : θ * T < T := by nlinarith
  have hlogs : Real.log (θ * T) < Real.log T := Real.strictMonoOn_log hlow hT hlt
  have hmap : MapsTo Real.exp (Icc (Real.log (θ * T)) (Real.log T)) (Icc (θ * T) T) := by
    intro z hz
    constructor
    · simpa only [Real.exp_log hlow] using Real.exp_le_exp.mpr hz.1
    · simpa only [Real.exp_log hT] using Real.exp_le_exp.mpr hz.2
  have hder (z : ℝ) (hz : z ∈ Ioo (Real.log (θ * T)) (Real.log T)) :
      HasDerivAt (fun z => d (Real.exp z)) (p (Real.exp z)) z := by
    have hm : Real.exp z ∈ Ioo (θ * T) T := by
      constructor
      · simpa only [Real.exp_log hlow] using Real.exp_lt_exp.mpr hz.1
      · simpa only [Real.exp_log hT] using Real.exp_lt_exp.mpr hz.2
    have h := (hd (Real.exp z) hm).comp z (Real.hasDerivAt_exp z)
    simpa only [Function.comp_def, div_mul_cancel₀ _ (Real.exp_ne_zero z)] using! h
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (fun z => d (Real.exp z))
    (fun z => p (Real.exp z)) hlogs (hc.comp Real.continuous_exp.continuousOn hmap) hder
  have hlog : Real.log T - Real.log (θ * T) = Real.log (θ⁻¹) := by
    rw [Real.log_mul hθ.ne' hT.ne', Real.log_inv]
    ring
  rw [Real.exp_log hT, Real.exp_log hlow, hlog] at he
  have hlogpos : 0 < Real.log (θ⁻¹) := by rw [← hlog]; linarith
  refine ⟨fun τ hτ => (hmono hτ ⟨hlt.le,le_rfl⟩ hτ.2).trans hδ,
    Real.exp z, ?_, ?_, ?_⟩
  · constructor
    · simpa only [Real.exp_log hlow] using Real.exp_lt_exp.mpr hz.1
    · simpa only [Real.exp_log hT] using Real.exp_lt_exp.mpr hz.2
  · rw [he]
    exact div_nonneg (sub_nonneg.mpr (hmono ⟨le_rfl,hlt.le⟩ ⟨hlt.le,le_rfl⟩ hlt.le)) hlogpos.le
  · rw [he]
    exact div_le_div_of_nonneg_right (by linarith) hlogpos.le
end RicciFlow.Analysis.Calculus
