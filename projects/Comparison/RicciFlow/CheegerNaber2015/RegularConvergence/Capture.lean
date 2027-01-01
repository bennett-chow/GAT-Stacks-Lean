/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.Windows

/-! The actual images cover a fixed compact regular subset of the limit. -/
noncomputable section
open Manifold Metric Set Filter Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
variable {n : ℕ} {N : Type*} [MetricSpace N] [ChartedSpace (Coordinates n) N]
  {J : Type*} {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Coordinates n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {C : RegularChartFamily J N M g}
  {P : ∀ i, M i → N} {O L K : Set N}
local notation "E" => Coordinates n

theorem RegularChartFamily.IsLocalComparison.eventually_covers_compact
    (h : C.IsLocalComparison P O) (ho : IsOpen O) (hK : IsCompact K)
    (hKL : K ⊆ interior L) (hLO : L ⊆ O) (hcov : K ⊆ ⋃ j, C.model j '' ball 0 (C.inner j)) :
    ∀ᶠ i in atTop, K ⊆ P i '' C.sourceWindow L i := by
  apply Metric.eventually_forall_of_compact_moving hK
  intro σ hσ z _ t ht hzt
  obtain ⟨j, x, hx, rfl⟩ := mem_iUnion.mp (hcov ht)
  have hxu : x ∈ C.openWindow L j := ⟨hx, hKL ht⟩
  have hnear := (C.isOpen_openWindow L j).mem_nhds hxu
  have hx' : x ∈ ball 0 (C.middle j) := ball_subset_ball (C.inner_lt j).le hx
  obtain ⟨R, hR, _, hsub, hstab⟩ := h.exists_stable_disk ho j hx' (hLO (interior_subset (hKL ht)))
    hnear
  have hxs : x ∈ (C.model j).source := C.source_eq j ▸ ball_subset_ball (C.middle_lt j).le hx'
  have htar := (C.model j).image_mem_nhds hxs (closedBall_mem_nhds x (show 0 < R/2 by positivity))
  filter_upwards [hσ.tendsto_atTop.eventually hstab, hzt.eventually htar] with i hi hzi
  exact image_mono ((image_mono hsub).trans (subset_iUnion (fun j =>
    C.chart j (σ i) '' C.openWindow L j) j)) (hi.2 hzi)

theorem RegularChartFamily.IsLocalComparison.eventually_controls_windows [Finite J]
    (h : C.IsLocalComparison P O) (hL : IsCompact L) (hLO : L ⊆ O) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ j, ∀ z ∈ C.openWindow L j,
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ (P i) (C.chart j i z) ∧
      dist (C.model j z) (P i (C.chart j i z)) < ε := by
  apply eventually_all.mpr
  intro j
  obtain ⟨hsm, hv, _⟩ := h.estimates j (C.compactWindow L j) (C.isCompact_compactWindow hL j)
    (C.compactWindow_subset j) (fun _ hz => hLO hz.2)
  filter_upwards [hsm, Metric.tendstoUniformlyOn_iff.mp hv ε hε] with i hi hi' z hz
  exact ⟨(hi z (C.openWindow_subset j hz)).1, hi' z (C.openWindow_subset j hz)⟩

end DifferentialGeometry.HarmonicRadius
