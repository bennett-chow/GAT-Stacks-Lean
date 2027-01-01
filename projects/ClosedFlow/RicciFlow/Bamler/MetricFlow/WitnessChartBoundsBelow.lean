/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923RStarWitness
/-! # Uniform actual witness chart bounds below a cutoff
The full closed chart windows stay strictly below any cutoff above the limiting
time. One positive scale and volume constant work for all sufficiently large
indices, including charts of dimension zero. This is an input to smooth-set
identification under time restriction, with the original witness points retained.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal
universe u v
namespace Bamler.MetricFlow.SmoothConvergence
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xInf : (P none).flow.SpaceTime}
/-- Actual witness charts have uniform bounds and whole closed windows below the cutoff. -/
theorem Witness.exists_eventually_uniform_chart_bounds_window_below
    (hS : Setting P C J H) (w : Witness C J hI hIn hcompat xInf)
    (htop : ∃ s ∈ I none, (xInf.time : ℝ) < s) {T : ℝ} (hT : (xInf.time : ℝ) < T) :
    ∃ r α : ℝ, 0 < r ∧ 0 < α ∧ ∀ᶠ k in atTop,
      ∃ (ψ : (P (some k)).flow.RegularChart) (y : ψ.Carrier)
        (ht : ((w.point k).time : ℝ) ∈ ψ.times),
        ψ.dim ≤ ⌊(H : ℝ) / 4⌋₊ ∧ ψ.toSpaceTime (y, ⟨_, ht⟩) = w.point k ∧
        (ψ.toChartFlow y (w.point k).time).Bounds r α ∧
        Icc (((w.point k).time : ℝ) - r ^ 2) ((w.point k).time + r ^ 2) ⊆
          ψ.openTimes ∩ Iio T := by
  obtain ⟨δ₀, hδ₀, hwin₀⟩ := hS.exists_eventually_Icc_subset_times w htop
  obtain ⟨β, hβ, hvol⟩ := w.exists_eventually_ofReal_le_regularBallVolume
  let δ := min δ₀ ((T - (xInf.time : ℝ)) / 4)
  have hδ : 0 < δ := lt_min hδ₀ (div_pos (sub_pos.mpr hT) (by norm_num))
  have hδ₀' : δ ≤ δ₀ := min_le_left _ _
  have hδT : δ ≤ (T - (xInf.time : ℝ)) / 4 := min_le_right _ _
  have hwin : ∀ᶠ k in atTop,
      Icc (((w.point k).time : ℝ) - δ) ((w.point k).time + δ) ⊆ (P (some k)).times := by
    filter_upwards [hwin₀] with k hk
    exact (Icc_subset_Icc (by linarith) (by linarith)).trans hk
  let r := min (w.scale / 2) (Real.sqrt (δ / 2))
  have hr : 0 < r := lt_min (half_pos w.scale_pos) (Real.sqrt_pos.mpr (half_pos hδ))
  have hrR : r ≤ w.scale / 2 := min_le_left _ _
  have hrδ : r ^ 2 < δ := by
    have h := pow_le_pow_left₀ hr.le (min_le_right (w.scale / 2) (Real.sqrt (δ / 2))) 2
    rw [Real.sq_sqrt (half_pos hδ).le] at h
    linarith
  let dims := Finset.range (⌊(H : ℝ) / 4⌋₊ + 1)
  have hne : dims.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let α := dims.inf' hne fun d => ChartRealization.ballVolumeConstant d w.scale β (r / 2)
  have hα : 0 < α := (Finset.lt_inf'_iff hne).mpr fun d _ =>
    ChartRealization.ballVolumeConstant_pos d w.scale_pos hβ (half_pos hr)
  refine ⟨r, α, hr, hα, ?_⟩
  have hcharts := w.eventually_exists_chart_bounds_window_of hS hwin hβ hvol hr hrR hrδ
  have hnear := w.converges.1.eventually (eventually_lt_nhds
    (show (xInf.time : ℝ) < xInf.time + δ by linarith))
  filter_upwards [hcharts, hnear] with k hk htk
  change ((w.point k).time : ℝ) < xInf.time + δ at htk
  obtain ⟨d, hd, ψ, hn, y, ht, happ, hb, hw⟩ := hk
  have hb' := (ChartFlow.bounds_cast hn _).mp hb
  refine ⟨ψ, y, ht, ?_, happ, ?_, ?_⟩
  · rw [hn]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  · exact ⟨hb'.isRicciFlowOn, hb'.isCompact_closure, hb'.curvature,
      (ENNReal.ofReal_le_ofReal (Finset.inf'_le _ hd)).trans hb'.volume⟩
  · intro s hs
    refine ⟨hw hs, ?_⟩
    change s < T
    linarith only [hs.2, htk, hrδ, hδT, hT]

end Bamler.MetricFlow.SmoothConvergence

