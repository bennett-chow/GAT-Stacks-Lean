/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! Finite source covers from actual bounded-distortion maps and target covers. -/
noncomputable section
open Set Metric
namespace Metric

/-- Choose a source point from every occupied target-cover ball. This transfers
an actual cover and its cardinal bound without requiring continuity of the map. -/
theorem exists_finset_cover_of_distortion_and_image_cover
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) {ε r : ℝ}
    (hd : ∀ x y, |dist (f x) (f y) - dist x y| ≤ ε)
    (s : Finset Y) (hcover : ∀ x, ∃ z ∈ s, dist (f x) z < r) :
    ∃ t : Finset X, t.card ≤ s.card ∧ ∀ x, ∃ y ∈ t, dist x y < 2 * r + ε := by
  classical
  let J := s.filter (fun z => ∃ x, dist (f x) z < r)
  let pick : {z // z ∈ J} → X := fun z =>
    Classical.choose ((Finset.mem_filter.mp z.property).2)
  have hpick (z : {z // z ∈ J}) : dist (f (pick z)) z < r :=
    Classical.choose_spec ((Finset.mem_filter.mp z.property).2)
  let t := J.attach.image pick
  refine ⟨t, ?_, ?_⟩
  · calc
      t.card ≤ J.attach.card := Finset.card_image_le
      _ = J.card := Finset.card_attach
      _ ≤ s.card := Finset.card_filter_le _ _
  · intro x
    obtain ⟨z, hzs, hz⟩ := hcover x
    have hzJ : z ∈ J := Finset.mem_filter.mpr ⟨hzs, x, hz⟩
    let z' : {z // z ∈ J} := ⟨z, hzJ⟩
    refine ⟨pick z', Finset.mem_image.mpr ⟨z', Finset.mem_attach _ _, rfl⟩, ?_⟩
    have hh := (abs_le.mp (hd x (pick z'))).1
    have ht := dist_triangle (f x) z (f (pick z'))
    have hn := hpick z'
    change dist (f (pick z')) z < r at hn
    rw [dist_comm z (f (pick z'))] at ht
    linarith
end Metric
