/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ChartRealizationProof
import RicciFlow.Bamler.Spacetime.FlowBox

/-! # A native spanning flow box around each surviving strict-past worldline -/
noncomputable section
open Set Filter Topology TopologicalSpace
open RicciFlow.Geometry Bamler.MetricFlow
open scoped Topology
universe u
namespace RicciFlow.Geometry.RicciFlowSpacetime
variable {I : Set ℝ} {M : Type u} [TopologicalSpace M] {S : RicciFlowSpacetime I M}

theorem survivalTimes_mem_nhdsWithin (x : M) {r : ℝ} (hr : r ∈ S.survivalTimes x) :
    S.survivalTimes x ∈ 𝓝[I] r := by
  obtain ⟨φ, hφ, ⟨c, t⟩, hc⟩ := S.exists_mem_range (S.survivalPoint x r)
  have he := (φ.time_eq_of_apply_eq hc).symm.trans (S.time_survivalPoint hr)
  obtain ⟨t, ht⟩ := t
  change t = r at he
  subst t
  exact mem_of_superset (φ.times_mem_nhdsWithin r ht) (times_subset_survivalTimes hφ ht hc.symm)

end RicciFlow.Geometry.RicciFlowSpacetime

namespace BryantBlueprint
open Bamler
variable {I : Set ℝ} {F : MetricFlow.{u} I} (hI : I.OrdConnected) (hN : I.Nontrivial)
  (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
local notation "𝒮" => F.regularPartSpacetime hI hN hc

/-- Survival from T to s persists on a common open spatial neighborhood
and a strictly larger two-sided time interval. The native regular flow-box
chart on this neighborhood spans both original times. -/
theorem exists_open_survival_window (hdom : Iio (0 : ℝ) ⊆ I) {t s : ℝ} {n : ℕ}
    (p : SliceManifold F t n) (ht : t < 0) (hs : s < 0)
    (hp : s ∈ (𝒮).survivalTimes (p : F.regularPart)) :
    ∃ (U : Opens (SliceManifold F t n)), p ∈ U ∧ ∃ a b : ℝ,
      a < min t s ∧ max t s < b ∧ b < 0 ∧
      ∀ y ∈ U, Icc a b ⊆ (𝒮).survivalTimes (y : F.regularPart) := by
  let V := (𝒮).survivalTimes (p : F.regularPart)
  have hpt : t ∈ V := by
    simpa only [regularPartSpacetime_time, p.time_val] using (𝒮).time_mem_survivalTimes p
  have hmin : min t s ∈ V := min_rec' (p := fun v => v ∈ V) hpt hp
  have hmax : max t s ∈ V := max_rec' (p := fun v => v ∈ V) hpt hp
  have hmax₀ : max t s < 0 := max_lt ht hs
  have hnear (r : ℝ) (hr : r ∈ V) (hr₀ : r < 0) : V ∈ 𝓝 r := by
    have h := RicciFlowSpacetime.survivalTimes_mem_nhdsWithin (S := 𝒮) (p : F.regularPart) hr
    rwa [nhdsWithin_eq_nhds.mpr (mem_of_superset (Iio_mem_nhds hr₀) hdom)] at h
  obtain ⟨a₀, b₀, ⟨ha, hb⟩, hv⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hnear _ hmin ((min_le_left t s).trans_lt ht))
  obtain ⟨a, ha₀, ham⟩ := exists_between ha
  have hav : a ∈ V := hv ⟨ha₀, ham.trans hb⟩
  obtain ⟨u, v, ⟨hu, hv⟩, hw⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hnear _ hmax hmax₀)
  obtain ⟨b, hmb, hb'⟩ := exists_between (lt_min hv hmax₀)
  have hbv : b ∈ V := hw ⟨hu.trans hmb, (lt_min_iff.mp hb').1⟩
  let R (r : ℝ) : Set (SliceManifold F t n) := {y | r ∈ (𝒮).survivalTimes (y : F.regularPart)}
  have hR (r : ℝ) : IsOpen (R r) :=
    ((𝒮).isOpen_setOf_mem_survivalTimes t r).preimage (SliceManifold.continuous_toSpacetimeSlice
      hI hN hc)
  refine ⟨⟨R a ∩ R b, (hR _).inter (hR _)⟩, ⟨hav, hbv⟩, a, b, ham, hmb,
    (lt_min_iff.mp hb').2, ?_⟩
  intro y hy
  exact ((𝒮).ordConnected_survivalTimes (y : F.regularPart)).out hy.1 hy.2

end BryantBlueprint
