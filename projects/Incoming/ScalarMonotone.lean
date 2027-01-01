/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace in the Chow–Lu argument.
-/
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.Linarith

/-! # A monotone correction at the original initial time

Use the concavity obtained from positive restarts, with d equal to the
real dimension. Only the two slices b and 2b enter the choice of slope.
There is no assumption on the value at time zero.
-/

open Set Filter
open scoped Topology

namespace MMPCheck

/-- The correction is independent of the spatial point. -/
noncomputable def scalarShift (d k t : ℝ) : ℝ :=
  d * t * Real.log t + k * t

theorem scalarShift_tendsto (d k : ℝ) :
    Tendsto (scalarShift d k) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (scalarShift d k) := by
    change Continuous (fun t : ℝ => d * t * Real.log t + k * t)
    simpa only [mul_assoc] using
      (show Continuous (fun t : ℝ => d * (t * Real.log t) + k * t) from
        (continuous_const.mul Real.continuous_mul_log).add (continuous_const.mul continuous_id'))
  simpa [scalarShift] using (hc.tendsto 0).mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)

/-- Compare every early secant with the single secant on [b, 2b]. -/
theorem scalar_secant_monotone {T b k : ℝ} (hb : 0 < b) (hT : 2 * b < T)
    {F : ℝ → ℝ} (hc : ConcaveOn ℝ (Ioo 0 T) F)
    (hk : k ≤ (F (2 * b) - F b) / b) :
    MonotoneOn (fun t => F t - k * t) (Ioc 0 b) := by
  have hbT : b ∈ Ioo 0 T := ⟨hb, by linarith only [hb, hT]⟩
  have h2 : 2 * b ∈ Ioo 0 T := ⟨by linarith only [hb], hT⟩
  have h2b : b < 2 * b := by linarith only [hb]
  have hlast : k ≤ (F (2 * b) - F b) / (2 * b - b) := by
    rwa [show 2 * b - b = b by linarith]
  intro a ha t ht hat
  rcases hat.eq_or_lt with rfl | hat'
  · exact le_rfl
  have haT : a ∈ Ioo 0 T := ⟨ha.1, ha.2.trans_lt hbT.2⟩
  have hs : k ≤ (F t - F a) / (t - a) := by
    rcases ht.2.eq_or_lt with htb | htb
    · subst t
      exact hlast.trans (hc.slope_anti_adjacent haT h2 hat' h2b)
    have htT : t ∈ Ioo 0 T := ⟨ht.1, htb.trans hbT.2⟩
    exact (hlast.trans (hc.slope_anti_adjacent htT h2 htb h2b)).trans
      (hc.slope_anti_adjacent haT hbT hat' htb)
  have h := (le_div_iff₀ (sub_pos.mpr hat')).mp hs
  rw [mul_sub] at h
  linarith only [h]

/-- Both bounds are on the original, uncorrected potential. The constant
k is common to every spatial point at which the hypotheses hold. -/
theorem scalar_monotone_of_concavity {T b d D : ℝ} (hb : 0 < b) (hT : 2 * b < T)
    {φ : ℝ → ℝ} (hc : ConcaveOn ℝ (Ioo 0 T) (fun t => φ t - d * t * Real.log t))
    (h₁ : |φ b| ≤ D) (h₂ : |φ (2 * b)| ≤ D) :
    let k := (-D - d * (2 * b) * Real.log (2 * b) - (D - d * b * Real.log b)) / b
    MonotoneOn (fun t => φ t - scalarShift d k t) (Ioc 0 b) := by
  intro k
  have hk : k ≤ ((φ (2 * b) - d * (2 * b) * Real.log (2 * b)) -
      (φ b - d * b * Real.log b)) / b := by
    apply div_le_div_of_nonneg_right _ hb.le
    linarith only [(abs_le.mp h₁).2, (abs_le.mp h₂).1]
  simpa only [scalarShift, sub_add_eq_sub_sub] using
    scalar_secant_monotone hb hT hc hk

/-- A convergent sequence at zero determines the full right limit for a
monotone profile. The sequence need not be chosen uniformly in space. -/
theorem scalar_tendsto_of_monotone_seq {b u : ℝ} {F : ℝ → ℝ}
    (hm : MonotoneOn F (Ioc 0 b))
    {σ : ℕ → ℝ} (hs : ∀ n, σ n ∈ Ioo 0 b)
    (hz : Tendsto σ atTop (𝓝 0))
    (hu : Tendsto (fun n => F (σ n)) atTop (𝓝 u)) :
    Tendsto F (𝓝[>] 0) (𝓝 u) := by
  refine tendsto_order.2 ⟨fun l hl => ?_, fun r hr => ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT ((hs 0).1.trans (hs 0).2)] with t ht
    apply hl.trans_le
    refine le_of_tendsto hu ?_
    filter_upwards [hz.eventually (gt_mem_nhds ht.1)] with n hn
    exact hm (Ioo_subset_Ioc_self (hs n)) (Ioo_subset_Ioc_self ht) (show σ n < t from hn).le
  · obtain ⟨n, hn⟩ := (hu.eventually (gt_mem_nhds hr)).exists
    filter_upwards [Ioo_mem_nhdsGT (hs n).1] with t ht
    exact (hm ⟨ht.1, ht.2.le.trans (hs n).2.le⟩
      (Ioo_subset_Ioc_self (hs n)) ht.2.le).trans_lt hn

end MMPCheck
