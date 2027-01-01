/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularChartInteriorTime

/-! # Interior time on overlapping regular-chart images -/
noncomputable section
open Set Filter Topology
open scoped Topology
namespace Bamler.MetricFlow
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- At a point admitting a regular chart whose time interval contains an open
neighborhood, every regular chart containing the point has an interior time. -/
theorem RegularChart.mem_interior_times_of_overlap (φ ψ : F.RegularChart)
    {t : ℝ} (hψ : t ∈ interior ψ.times) (x : ψ.Carrier)
    (h : ψ.toSpaceTime (x, ⟨t, interior_subset hψ⟩) ∈ range φ.toSpaceTime) :
    t ∈ interior φ.times := by
  let v (s : ψ.times) := ψ.toSpaceTime (x,s)
  have ho : IsOpen (v ⁻¹' range φ.toSpaceTime) :=
    φ.isOpenEmbedding_toSpaceTime.isOpen_range.preimage
      (ψ.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨U,hU,heq⟩ := isOpen_induced_iff.mp ho
  have htU : t ∈ U := by
    change (⟨t,interior_subset hψ⟩ : ψ.times) ∈ Subtype.val ⁻¹' U
    rw [heq]
    exact h
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset (inter_mem (hU.mem_nhds htU) (mem_interior_iff_mem_nhds.mp hψ))
  intro s hs
  let r : ψ.times := ⟨s,hs.2⟩
  have hm : r ∈ v ⁻¹' range φ.toSpaceTime := heq ▸ hs.1
  obtain ⟨⟨_,τ⟩,hτ⟩ := hm
  exact (show (τ : ℝ) = s from congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hτ) ▸ τ.2

end Bamler.MetricFlow
