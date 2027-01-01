/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.MetricSpace.Thickening

/-! # A uniform vertical tolerance for a compact graph

An open relation containing a continuous graph over a compact set contains
every sufficiently small uniform perturbation of its second coordinate.
-/

open Set Metric
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- An open condition on the graph of a continuous map persists under a
uniformly small change of its values over a compact subset. -/
theorem IsCompact.exists_graph_tolerance {K : Set X} (hK : IsCompact K)
    {f : X → Y} (hf : ContinuousOn f K) {W : Set (X × Y)} (hW : IsOpen W)
    (hgraph : ∀ x ∈ K, (x, f x) ∈ W) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ∀ y, dist y (f x) < ε → (x, y) ∈ W := by
  have hc : IsCompact ((fun x => (x, f x)) '' K) :=
    hK.image_of_continuousOn (continuousOn_id.prodMk hf)
  obtain ⟨ε, hε, he⟩ := hc.exists_thickening_subset_open hW (by
    rintro _ ⟨x, hx, rfl⟩
    exact hgraph x hx)
  refine ⟨ε, hε, ?_⟩
  intro x hx y hy
  apply he
  rw [mem_thickening_iff]
  refine ⟨(x, f x), ⟨x, hx, rfl⟩, ?_⟩
  simpa only [dist_prod_same_left] using hy
