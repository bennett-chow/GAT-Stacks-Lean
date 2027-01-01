/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Tactic.Linarith

/-! # Compact carriers inside the original open time interval -/

set_option autoImplicit false
open Set Filter
open scoped Topology
namespace MeasureTheory

/-- A closed integration slab and two admissible endpoint times fit strictly
inside one compact carrier contained in the original open interval. -/
theorem exists_ambient_interval_carrier
    {O : Set ℝ} (hO : IsOpen O) (hOI : OrdConnected O)
    {a b t s : ℝ} (hab : a ≤ b) (hJ : Icc a b ⊆ O) (ht : t ∈ O) (hs : s ∈ O) :
    ∃ A B : ℝ, A < B ∧ Icc A B ⊆ O ∧ Icc a b ⊆ Ioo A B ∧
      t ∈ Ioo A B ∧ s ∈ Ioo A B := by
  let l := min a (min t s)
  let r := max b (max t s)
  have hl : l ∈ O := min_rec' (· ∈ O) (hJ ⟨le_rfl, hab⟩) (min_rec' (· ∈ O) ht hs)
  have hr : r ∈ O := max_rec' (· ∈ O) (hJ ⟨hab, le_rfl⟩) (max_rec' (· ∈ O) ht hs)
  obtain ⟨α, β, hlαβ, hαβ⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hO.mem_nhds hl)
  obtain ⟨γ, δ, hrγδ, hγδ⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hO.mem_nhds hr)
  let A := (α + l) / 2
  let B := (r + δ) / 2
  have hAl : A < l := by dsimp only [A]; linarith [hlαβ.1]
  have hrB : r < B := by dsimp only [B]; linarith [hrγδ.2]
  have hAO : A ∈ O := hαβ ⟨by dsimp only [A]; linarith [hlαβ.1], hAl.trans hlαβ.2⟩
  have hBO : B ∈ O := hγδ ⟨hrγδ.1.trans hrB, by dsimp only [B]; linarith [hrγδ.2]⟩
  have hla : l ≤ a := min_le_left _ _
  have hlts : l ≤ min t s := min_le_right _ _
  have hbr : b ≤ r := le_max_left _ _
  have htsr : max t s ≤ r := le_max_right _ _
  refine ⟨A, B, hAl.trans_le (hla.trans (hab.trans (hbr.trans hrB.le))),
    hOI.out hAO hBO, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨hAl.trans_le (hla.trans hx.1), (hx.2.trans hbr).trans_lt hrB⟩
  · exact ⟨hAl.trans_le (hlts.trans (min_le_left _ _)),
      ((le_max_left _ _).trans htsr).trans_lt hrB⟩
  · exact ⟨hAl.trans_le (hlts.trans (min_le_right _ _)),
      ((le_max_right _ _).trans htsr).trans_lt hrB⟩

end MeasureTheory
