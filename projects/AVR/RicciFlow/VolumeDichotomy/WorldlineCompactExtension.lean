/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Spacetime.FlowBox
import Mathlib.Topology.Compactness.Compact

/-! # Extending actual spacetime worldlines from compact endpoint trapping -/
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.VolumeDichotomy
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
variable {I : Set ℝ} {X : Type*} [TopologicalSpace X] (S : RicciFlowSpacetime I X)

/-- A cluster point of an actual worldline at a finite limiting time supplies
continuation to that time through its genuine atlas product chart. -/
theorem worldline_survives_of_mapClusterPt
    (x z : X) (u : ℕ → ℝ) (hu : ∀ n, u n ∈ S.survivalTimes x) {b : ℝ}
    (ht : Tendsto u atTop (𝓝 b))
    (hz : MapClusterPt z atTop (fun n => S.survivalPoint x (u n))) :
    b ∈ S.survivalTimes x := by
  have htime : Tendsto (fun n => S.time (S.survivalPoint x (u n))) atTop (𝓝 b) := by
    convert ht using 1
    funext n
    exact S.time_survivalPoint (hu n)
  have hcz := hz.continuousAt_comp S.continuous_time.continuousAt
  have htb : S.time z = b := eq_of_nhds_neBot (ClusterPt.mono hcz htime)
  obtain ⟨φ,hφ,p,hp⟩ := S.exists_mem_range z
  have hbφ : b ∈ φ.times := by
    have he : (p.2 : ℝ) = b := (φ.time_eq_of_apply_eq hp).symm.trans htb
    exact he ▸ p.2.2
  obtain ⟨n,hn⟩ := (hz.frequently (φ.isOpen_range.mem_nhds ⟨p,hp⟩)).exists
  obtain ⟨⟨a,⟨r,hr⟩⟩,ha⟩ := hn
  have hrn : r = u n := (φ.time_eq_of_apply_eq ha).symm.trans (S.time_survivalPoint (hu n))
  subst r
  exact (S.times_subset_survivalTimes hφ hr ha.symm) hbφ

/-- Compact trapping near a finite endpoint rules out termination of an actual
worldline. The compact set is in spacetime, not an assumed complete ordinary flow. -/
theorem worldline_survives_of_compact_trapping
    (x : X) (u : ℕ → ℝ) (hu : ∀ n, u n ∈ S.survivalTimes x) {b : ℝ}
    (ht : Tendsto u atTop (𝓝 b)) {K : Set X} (hK : IsCompact K)
    (htrap : ∃ᶠ n in atTop, S.survivalPoint x (u n) ∈ K) :
    b ∈ S.survivalTimes x := by
  obtain ⟨z,_,hz⟩ := hK.exists_mapClusterPt_of_frequently htrap
  exact worldline_survives_of_mapClusterPt S x z u hu ht hz

/-- The actual maximal worldline domain is relatively open in the spacetime
interval, by continuation through a genuine atlas chart at any surviving point. -/
theorem worldline_survivalTimes_mem_nhdsWithin (x : X) {s : ℝ}
    (hs : s ∈ S.survivalTimes x) : S.survivalTimes x ∈ 𝓝[I] s := by
  obtain ⟨φ,hφ,⟨a,⟨r,hr⟩⟩,ha⟩ := S.exists_mem_range (S.survivalPoint x s)
  have hrs : r = s := (φ.time_eq_of_apply_eq ha).symm.trans (S.time_survivalPoint hs)
  subst r
  exact Filter.mem_of_superset (φ.times_mem_nhdsWithin s hr)
    (S.times_subset_survivalTimes hφ hr ha.symm)

/-- Compact trapping at an interior endpoint actually continues the worldline
past that endpoint on a two-sided time neighborhood. -/
theorem worldline_continues_past_compact_endpoint
    (x : X) (u : ℕ → ℝ) (hu : ∀ n, u n ∈ S.survivalTimes x) {b : ℝ}
    (ht : Tendsto u atTop (𝓝 b)) (hb : b ∈ interior I)
    {K : Set X} (hK : IsCompact K)
    (htrap : ∃ᶠ n in atTop, S.survivalPoint x (u n) ∈ K) :
    ∃ ε > 0, Ioo (b - ε) (b + ε) ⊆ S.survivalTimes x := by
  have hs := worldline_survives_of_compact_trapping S x u hu ht hK htrap
  have hnhds := worldline_survivalTimes_mem_nhdsWithin S x hs
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hb)] at hnhds
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hnhds
  exact ⟨ε,hε, by simpa only [Real.ball_eq_Ioo] using hsub⟩

/-- The actual survival map carries a compact spatial set over a compact common
time window into a compact spacetime set. This is the tube used in endpoint trapping. -/
theorem worldline_isCompact_tube (t : ℝ) {K : Set (S.slice t)} (hK : IsCompact K)
    {J : Set ℝ} (hJ : IsCompact J)
    (hsurv : ∀ y ∈ K, ∀ s ∈ J, s ∈ S.survivalTimes y) :
    IsCompact ((fun p : S.slice t × ℝ => S.survivalPoint p.1 p.2) '' (K ×ˢ J)) := by
  have hcont : ContinuousOn (fun p : S.slice t × ℝ => S.survivalPoint p.1 p.2) (K ×ˢ J) := by
    apply (S.continuousOn_survivalPoint_prod t).comp
      (show Continuous (fun p : S.slice t × ℝ => ((p.1 : X),p.2)) by fun_prop).continuousOn
    intro p hp
    exact ⟨p.1.2, hsurv p.1 hp.1 p.2 hp.2⟩
  exact (hK.prod hJ).image_of_continuousOn hcont

end RicciFlow.VolumeDichotomy
