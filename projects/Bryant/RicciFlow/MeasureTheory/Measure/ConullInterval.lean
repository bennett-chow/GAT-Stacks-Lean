/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.LeftRightNhds
/-! # Conull interval domains approach their upper endpoint -/
universe u v w
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Set.OrdConnected
/-- A conull subset of an order-connected real set has actual times
approaching its finite supremum from the left, provided the original set has
one time strictly below it. The resulting actual-domain left filter is nontrivial.
Use positive volume of an actual open interval, not an assumed full time domain. -/
theorem comap_coe_nhdsLT_neBot_of_conull
    {I G : Set ℝ} {T s : ℝ} (hI : OrdConnected I) (hT : IsLUB I T)
    (hs : s ∈ I) (hsT : s < T) (hnull : volume (I \ G) = 0) :
    NeBot (comap (Subtype.val : G → ℝ) (𝓝[<] T)) := by
  apply comap_neBot
  intro U hU
  obtain ⟨a, ha, haU⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hsT).mp hU
  obtain ⟨v, hvI, hmv, hvT⟩ := hT.exists_between (max_lt ha hsT)
  have hsub : Ioo (max a s) v ⊆ I := by
    intro x hx
    exact hI.out hs hvI ⟨(le_max_right a s).trans hx.1.le, hx.2.le⟩
  have hpos : 0 < volume (Ioo (max a s) v) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hmv)
  have hn : ¬ Ioo (max a s) v ⊆ I \ G := by
    intro h
    have hz := measure_mono_null h hnull
    exact hpos.ne' hz
  obtain ⟨x, hx, hnot⟩ := not_subset.mp hn
  have hxG : x ∈ G := by
    by_contra hnG
    exact hnot ⟨hsub hx, hnG⟩
  exact ⟨⟨x, hxG⟩, haU ⟨(le_max_left a s).trans_lt hx.1, hx.2.trans_le hvT⟩⟩
end Set.OrdConnected
