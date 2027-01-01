/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.DiskControl

/-! Compact collision control across two distinct original harmonic charts. -/
noncomputable section
open Manifold Metric Set Filter Function
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
variable {n : ℕ} {N : Type*} [MetricSpace N] [ChartedSpace (Coordinates n) N]
  {J : Type*} {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Coordinates n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, ConnectedSpace (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {C : RegularChartFamily J N M g}
  {P : ∀ i, M i → N} {O : Set N}
local notation "E" => Coordinates n

/-- When two local parameter regions have the same limiting point, the source ellipticity
places both sequences in a single injectivity disk. Distinct limiting points stay distinct. -/
theorem RegularChartFamily.IsLocalComparison.eventually_separates_pairs
    (h : C.IsLocalComparison P O)
    (ho : IsOpen O) (j k : J) {A B : Set E} (hA : IsCompact A) (hB : IsCompact B)
    (hAj : A ⊆ ball 0 (C.middle j)) (hBk : B ⊆ ball 0 (C.middle k))
    (hAO : MapsTo (C.model j) A O) (hBO : MapsTo (C.model k) B O) :
    ∀ᶠ i in atTop, ∀ a ∈ A, ∀ b ∈ B, P i (C.chart j i a) = P i (C.chart k i b) →
      C.chart j i a = C.chart k i b := by
  have hA' := (h.estimates j A hA hAj hAO).2.1
  have hB' := (h.estimates k B hB hBk hBO).2.1
  have hcA := (C.model j).continuousOn.mono
    (C.source_eq j ▸ hAj.trans (ball_subset_ball (C.middle_lt j).le))
  have hcB := (C.model k).continuousOn.mono
    (C.source_eq k ▸ hBk.trans (ball_subset_ball (C.middle_lt k).le))
  suffices hp : ∀ᶠ i in atTop, ∀ ab ∈ A ×ˢ B, P i (C.chart j i ab.1) = P i (C.chart k i ab.2) →
      C.chart j i ab.1 = C.chart k i ab.2 from
    hp.mono fun i hi a ha b hb => hi (a,b) ⟨ha,hb⟩
  apply Metric.eventually_forall_of_compact_moving (hA.prod hB)
  intro σ hσ z hz t ht hzt
  have hfst := (continuous_fst.tendsto t).comp hzt
  have hsnd := (continuous_snd.tendsto t).comp hzt
  have h₁ := Metric.tendsto_uniform_moving hA' hcA hσ.tendsto_atTop (fun i => (hz i).1) ht.1 hfst
  have h₂ := Metric.tendsto_uniform_moving hB' hcB hσ.tendsto_atTop (fun i => (hz i).2) ht.2 hsnd
  by_cases he : C.model j t.1 = C.model k t.2
  · obtain ⟨R, hR, hmargin, _, hstab⟩ := h.exists_stable_disk ho j (hAj ht.1) (hAO ht.1) univ_mem
    have hmodel := (hcB _ ht.2).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hsnd, Eventually.of_forall (fun i => (hz i).2)⟩)
    have hclose := hmodel.eventually (isOpen_ball.mem_nhds (mem_ball_self (x := C.model k t.2)
      (show 0 < R/4 by positivity)))
    filter_upwards [hσ.tendsto_atTop.eventually hstab, hfst.eventually (closedBall_mem_nhds _ hR),
      hσ.tendsto_atTop.eventually (C.cross j k (R/4) (by positivity)), hclose] with i hi hzi hd hb
    intro hEq
    have ha := hd t.1 (ball_subset_closedBall (hAj ht.1)) (z i).2
      (ball_subset_closedBall (hBk (hz i).2))
    have hbd : dist (C.model j t.1) (C.model k (z i).2) < R/4 := by
      rw [he, dist_comm]; exact hb
    have hnear : riemannianEDistOf (g (σ i)) (C.chart j (σ i) t.1) (C.chart k (σ i) (z i).2) <
        ENNReal.ofReal (R * (1/2)) := by
      apply (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top _ _ _)).mpr
      linarith [(abs_lt.mp ha).2]
    obtain ⟨b, hbr, hbe⟩ := ((C.harmonic j (σ i)).chart.mem_image_and_edist_symm_of_edist_lt
      (C.harmonic j (σ i)).ellipticity t.1 hR hmargin hnear).1
    have hb' := hi.1 hzi (ball_subset_closedBall hbr) (hEq.trans (congrArg (P (σ i)) hbe.symm))
    exact (congrArg (C.chart j (σ i)) hb').trans hbe
  · have hfar : ∀ᶠ i in atTop,
        P (σ i) (C.chart j (σ i) (z i).1) ≠ P (σ i) (C.chart k (σ i) (z i).2) := by
      by_contra! hf
      exact he (tendsto_nhds_unique_of_frequently_eq h₁ h₂ hf)
    exact hfar.mono fun _ hi hh => (hi hh).elim

end DifferentialGeometry.HarmonicRadius
