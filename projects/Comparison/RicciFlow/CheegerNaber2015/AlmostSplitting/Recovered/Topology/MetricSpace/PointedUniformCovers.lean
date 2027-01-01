/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.ApproximationCoverTransfer
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.Pointed

/-! Uniform eventual covers of actual source balls in a proper pointed limit. -/
noncomputable section
open Set Filter Metric
namespace Metric

/-- A proper pointed limit bounds the covering numbers of each fixed source
ball eventually. The source maps need not be continuous or onto. -/
theorem TendstoPointedGromovHausdorff.eventually_closedBall_finset_covers
    {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] {o : ∀ i, X i}
    {Y : Type*} [PseudoMetricSpace Y] [ProperSpace Y] {p : Y}
    (hlim : TendstoPointedGromovHausdorff X o p)
    {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ i in atTop,
      ∃ s : Finset (closedBall (o i) R), s.card ≤ K ∧
        ∀ y : closedBall (o i) R, ∃ x ∈ s, dist y x < ε := by
  classical
  let η := min (ε / 4) (1 / 4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hηε : η ≤ ε / 4 := min_le_left _ _
  have hη1 : η ≤ 1 / 4 := min_le_right _ _
  obtain ⟨s, _, hs, hcover⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_closedBall p (R + 1)).totallyBounded (ε / 4) (by positivity)
  refine ⟨hs.toFinset.card, ?_⟩
  filter_upwards [hlim (R + 1) (by positivity) η hη] with i hi
  obtain ⟨f, hf0, hfd, _⟩ := hi
  let inc : closedBall (o i) R → ball (o i) (R + 1) :=
    fun x => ⟨x, by
      have hx : dist (x : X i) (o i) ≤ R := x.property
      change dist (x : X i) (o i) < R + 1
      linarith⟩
  let F := f ∘ inc
  have hFd (x y : closedBall (o i) R) : |dist (F x) (F y) - dist x y| ≤ η :=
    hfd (inc x) (inc y)
  have hFc (x : closedBall (o i) R) : ∃ z ∈ hs.toFinset, dist (F x) z < ε / 4 := by
    have hh := (abs_le.mp (hfd (inc x) ⟨o i, mem_ball_self (by positivity)⟩)).2
    rw [hf0] at hh
    change dist (F x) p - dist (x : X i) (o i) ≤ η at hh
    have hmem : F x ∈ closedBall p (R + 1) := by
      change dist (F x) p ≤ R + 1
      have hx : dist (x : X i) (o i) ≤ R := x.property
      linarith
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hcover hmem)
    exact ⟨z, hs.mem_toFinset.mpr hz, hxz⟩
  obtain ⟨t, ht, htc⟩ := exists_finset_cover_of_distortion_and_image_cover F hFd hs.toFinset hFc
  refine ⟨t, ht, fun y => ?_⟩
  obtain ⟨x, hx, hdist⟩ := htc y
  exact ⟨x, hx, hdist.trans_le (by linarith)⟩
end Metric
