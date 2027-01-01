/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedSurvivalWindow
import RicciFlow.Bamler.MetricFlow.ParabolicLimitExtensionStage

/-! # Time continuation from whole-slice survival -/
noncomputable section
open Set Filter Topology
open RicciFlow.Geometry
open scoped Topology
universe u
namespace RicciFlow.Geometry.RicciFlowSpacetime
variable {I : Set ℝ} {M : Type u} [TopologicalSpace M] {S : RicciFlowSpacetime I M}

/-- Reverse an actual worldline on its closed interval. -/
theorem SurvivesTo.reverse_track {x y : M} {s : ℝ} (h : S.SurvivesTo x s y) :
    S.SurvivesTo y (S.time x) x := by
  have he := h.time_eq
  obtain ⟨γ, hγ, hx, hy⟩ := h
  exact ⟨γ, by rw [he, uIcc_comm]; exact hγ, he.symm ▸ hy, hx⟩

/-- If survival between points of each slice is equivalent on an open connected
interval, then every worldline through that interval survives throughout it. -/
theorem survival_of_whole_slices {J : Set ℝ} (hJI : J ⊆ I)
    (ho : IsOpen J) (hconn : IsPreconnected J)
    (hne : ∀ r ∈ J, ∃ y : M, S.time y = r)
    (hall : ∀ (y z : M), S.time y = S.time z → S.time y ∈ J → ∀ r ∈ J,
      r ∈ S.survivalTimes y → r ∈ S.survivalTimes z)
    (x : M) (hx : S.time x ∈ J) : J ⊆ S.survivalTimes x := by
  let U := J ∩ S.survivalTimes x
  have hs (y : M) (r : ℝ) (hr : r ∈ J) (h : r ∈ S.survivalTimes y) :
      S.survivalTimes y ∈ 𝓝 r := by
    have hi : I ∈ 𝓝 r := mem_of_superset (ho.mem_nhds hr) hJI
    simpa only [nhdsWithin_eq_nhds.mpr hi] using survivalTimes_mem_nhdsWithin y h
  have hu : IsOpen U := isOpen_iff_mem_nhds.mpr fun r hr =>
    inter_mem (ho.mem_nhds hr.1) (hs x r hr.1 hr.2)
  have hxu : S.time x ∈ U := ⟨hx, S.time_mem_survivalTimes x⟩
  have hc : closure U ∩ J ⊆ U := by
    rintro r ⟨hr, hrJ⟩
    obtain ⟨y, hy⟩ := hne r hrJ
    have hy' : r ∈ S.survivalTimes y := hy ▸ S.time_mem_survivalTimes y
    obtain ⟨v, hv, hvU⟩ := mem_closure_iff_nhds.mp hr (S.survivalTimes y) (hs y r hrJ hy')
    have hvJ : v ∈ J := hvU.1
    have h₁ := survivesTo_survivalPoint (show v ∈ S.survivalTimes x from hvU.2)
    have h₂ := survivesTo_survivalPoint hv
    have hback : r ∈ S.survivalTimes (S.survivalPoint y v) :=
      hy ▸ h₂.reverse_track.mem_survivalTimes
    have hnext := hall _ _ (h₂.time_eq.trans h₁.time_eq.symm) (h₂.time_eq.symm ▸ hvJ)
      r hrJ hback
    exact ⟨hrJ, (h₁.trans (survivesTo_survivalPoint hnext)).mem_survivalTimes⟩
  exact fun r hr => (hconn.subset_of_closure_inter_subset hu ⟨S.time x, hx, hxu⟩ hc hr).2

end RicciFlow.Geometry.RicciFlowSpacetime
