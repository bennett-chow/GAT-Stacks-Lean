/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith

/-! # Ambient buffers for an embedded parameter branch

Source: Chow--Jiang--Naber, working revision V200, Chapter2,
p:spherical:embedded_c1_image, and Chapter6,
c:reifenberg:intrinsic_old_spherical_image.
The exact maps, original metric and arbitrary queried subsets are retained.
-/

open Set Filter Metric Topology
open scoped Topology

/-- An inducing map identifies a parameter neighborhood with a relative
image neighborhood. A smaller ambient ball also has a uniform buffer in
any prescribed ambient neighborhood. -/
theorem Topology.IsInducing.exists_pos_ball_image_inter_subset
    {P X : Type*} [TopologicalSpace P] [PseudoMetricSpace X]
    {f : P → X} (hf : IsInducing f) {a : P} {V : Set P} (hV : V ∈ 𝓝 a)
    {W : Set X} (hW : W ∈ 𝓝 (f a)) :
    ∃ r : ℝ, 0 < r ∧ range f ∩ ball (f a) r ⊆ f '' V ∧
      ∀ x ∈ ball (f a) r, ball x r ⊆ W := by
  obtain ⟨b, hb, hbranch⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hf.image_mem_nhdsWithin hV)
  obtain ⟨c, hc, hambient⟩ := Metric.mem_nhds_iff.mp hW
  let r := min b (c / 2)
  have hr : 0 < r := lt_min hb (half_pos hc)
  have hrb : r ≤ b := min_le_left _ _
  have hrc : r ≤ c / 2 := min_le_right _ _
  refine ⟨r, hr, ?_, ?_⟩
  · intro x hx
    exact hbranch ⟨ball_subset_ball hrb hx.2, hx.1⟩
  · intro x hx y hy
    apply hambient
    have hx' : dist x (f a) < r := hx
    have hy' : dist y x < r := hy
    have ht := dist_triangle y x (f a)
    change dist y (f a) < c
    linarith
