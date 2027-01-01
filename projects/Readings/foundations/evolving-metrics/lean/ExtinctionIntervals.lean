/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # Reading finite clock increments from the extinction time -/

noncomputable section
open Filter Set Real
open scoped Topology

namespace RicciFlow.Analysis.ExtinctionIntervals

/-- Remaining ordinary time in the logarithmic coordinate σ. -/
def remaining (T σ : ℝ) : ℝ := T * Real.exp (-σ)

-- BEGIN READER remaining_ratio
theorem remaining_ratio {T : ℝ} (hT : 0 < T) (u v : ℝ) :
    remaining T v / remaining T u = Real.exp (-(v - u)) := by
  unfold remaining
  rw [neg_sub, Real.exp_sub, Real.exp_neg, Real.exp_neg]
  field_simp
-- END READER remaining_ratio

-- BEGIN READER remaining_halves
theorem remaining_halves {T : ℝ} (hT : 0 < T) (s : ℝ) :
    remaining T (s + Real.log 2) = remaining T s / 2 := by
  have h := remaining_ratio hT s (s + Real.log 2)
  have hs : 0 < remaining T s := mul_pos hT (Real.exp_pos _)
  rw [add_sub_cancel_left, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
  exact (div_eq_iff hs.ne').1 h |>.trans (by ring)
-- END READER remaining_halves

variable {τ c : ℝ → ℝ}

-- BEGIN READER mean_clock_rate
theorem mean_clock_rate (hcont : ContinuousOn τ (Ici 0))
    (hder : ∀ s, 0 < s → HasDerivAt τ (c s) s) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    ∃ ξ ∈ Ioo u v, τ v - τ u = c ξ * (v - u) := by
  have hsub : Icc u v ⊆ Ici 0 := fun _ hx => hu.trans hx.1
  obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope τ c huv (hcont.mono hsub)
    (fun s hs => hder s (hu.trans_lt hs.1))
  exact ⟨ξ, hξ, ((eq_div_iff (sub_pos.2 huv).ne').1 he).symm⟩
-- END READER mean_clock_rate

-- BEGIN READER clock_increment_error
theorem clock_increment_error (hcont : ContinuousOn τ (Ici 0))
    (hder : ∀ s, 0 < s → HasDerivAt τ (c s) s) {u h C ε : ℝ}
    (hu : 0 ≤ u) (hh : 0 ≤ h) (hnear : ∀ s ∈ Icc u (u + h), |c s - C| ≤ ε) :
    |τ (u + h) - τ u - C * h| ≤ ε * h := by
  rcases eq_or_lt_of_le hh with e | hpos
  · simp [← e]
  obtain ⟨ξ, hξ, he⟩ := mean_clock_rate hcont hder hu (lt_add_of_pos_right u hpos)
  rw [add_sub_cancel_left] at he
  rw [he, ← sub_mul, abs_mul, abs_of_nonneg hh]
  exact mul_le_mul_of_nonneg_right (hnear ξ ⟨hξ.1.le, hξ.2.le⟩) hh
-- END READER clock_increment_error

-- BEGIN READER fixed_log_interval
theorem fixed_log_interval (hcont : ContinuousOn τ (Ici 0))
    (hder : ∀ s, 0 < s → HasDerivAt τ (c s) s) {C h : ℝ}
    (hc : Tendsto c atTop (𝓝 C)) (hh : 0 ≤ h)
    (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (htop : Tendsto u atTop atTop) :
    Tendsto (fun n => τ (u n + h) - τ (u n)) atTop (𝓝 (C * h)) := by
  rcases eq_or_lt_of_le hh with e | hp
  · simp [← e]
  choose ξ hξ he using fun n => mean_clock_rate hcont hder (hu n) (lt_add_of_pos_right (u n) hp)
  have hmid : Tendsto ξ atTop atTop := tendsto_atTop.2 fun b =>
    (tendsto_atTop.1 htop b).mono fun n hn => hn.trans (hξ n).1.le
  simpa only [he, add_sub_cancel_left, Function.comp_apply] using
    ((hc.comp hmid).mul (tendsto_const_nhds (x := h)))
-- END READER fixed_log_interval

-- BEGIN READER fixed_clock_interval
theorem fixed_clock_interval (hcont : ContinuousOn τ (Ici 0))
    (hder : ∀ s, 0 < s → HasDerivAt τ (c s) s)
    {C Δ T : ℝ} (hC : 0 < C) (hT : 0 < T) (hcpos : ∀ s, 0 < s → 0 < c s)
    (hc : Tendsto c atTop (𝓝 C)) (u v : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
    (huv : ∀ n, u n < v n) (htop : Tendsto u atTop atTop)
    (helapsed : ∀ n, τ (v n) - τ (u n) = Δ) :
    Tendsto (fun n => remaining T (v n) / remaining T (u n)) atTop
      (𝓝 (Real.exp (-(Δ / C)))) := by
  choose ξ hξ he using fun n => mean_clock_rate hcont hder (hu n) (huv n)
  have hmid : Tendsto ξ atTop atTop := tendsto_atTop.2 fun b =>
    (tendsto_atTop.1 htop b).mono fun n hn => hn.trans (hξ n).1.le
  have hd (n : ℕ) : v n - u n = Δ / c (ξ n) := by
    apply (eq_div_iff (hcpos _ ((hu n).trans_lt (hξ n).1)).ne').2
    rw [mul_comm, ← he n, helapsed]
  simp only [remaining_ratio hT, hd]
  exact Real.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_const_nhds.div (hc.comp hmid) hC.ne').neg)
-- END READER fixed_clock_interval

end RicciFlow.Analysis.ExtinctionIntervals
