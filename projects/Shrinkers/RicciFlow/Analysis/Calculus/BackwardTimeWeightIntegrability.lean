/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.BackwardTimeWeight

/-! # Recovering integrability from an inverse backward-time weight -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory

namespace intervalIntegral

/-- On a closed band before the terminal time, integrability with an
inverse-power backward-time weight implies unweighted integrability.
No sign or continuity assumption on the observable or measure is needed. -/
theorem intervalIntegrable_of_inv_pow_weight
    {μ : Measure ℝ} {s d T : ℝ} {F : ℝ → ℝ}
    (hsd : s ≤ d) (hdT : d < T) (k : ℕ)
    (hF : IntervalIntegrable (fun t => (T - t)⁻¹ ^ k * F t) μ s d) :
    IntervalIntegrable F μ s d := by
  have hc : ContinuousOn (fun t : ℝ => (T - t) ^ k) (uIcc s d) :=
    ((continuous_const.sub continuous_id).pow k).continuousOn
  apply (hF.continuousOn_mul hc).congr
  intro t ht
  have htd : t ≤ d := by
    rw [uIoc_of_le hsd] at ht
    exact ht.2
  have hτ : T - t ≠ 0 := ne_of_gt (sub_pos.mpr (htd.trans_lt hdT))
  dsimp only
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hτ, one_pow, one_mul]

end intervalIntegral
