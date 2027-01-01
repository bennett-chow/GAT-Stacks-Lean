/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Order.Filter.Finite

/-!
# Packing bounds pass to Hausdorff limits through finite families

The separate limit step in Chapter9 following
`e:tildeS_definition`. A uniform finite-stage bound is an explicit hypothesis;
this does not establish that missing bound. No nesting of stagewise selected
families is required. Extended Hausdorff distance avoids a false zero-distance
interpretation when a set is empty or at infinite Hausdorff distance.
-/

open Filter Set
open scoped Topology ENNReal
namespace Metric
variable {E J I : Type*} [PseudoMetricSpace E]
  {l : Filter J} {Ss : J → Set E} {S : Set E}

/-- An open set meeting a Hausdorff limit eventually meets each approximating
set; no nesting or selected convergence of points is assumed. -/
theorem eventually_inter_nonempty_of_tendsto_hausdorffEDist
    (hS : Tendsto (fun j => hausdorffEDist (Ss j) S) l (𝓝 0))
    {U : Set E} (hU : IsOpen U) (hmeet : (U ∩ S).Nonempty) :
    ∀ᶠ j in l, (U ∩ Ss j).Nonempty := by
  obtain ⟨x, hxU, hxS⟩ := hmeet
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hxU
  have hlt : ∀ᶠ j in l, hausdorffEDist (Ss j) S < ENNReal.ofReal r :=
    hS.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hr))
  filter_upwards [hlt] with j hj
  rw [hausdorffEDist_comm] at hj
  obtain ⟨y, hy, hxy⟩ := exists_edist_lt_of_hausdorffEDist_lt hxS hj
  have hdist : dist y x < r := by
    simpa only [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr, dist_comm] using hxy
  exact ⟨y, hsub hdist, hy⟩

/-- A uniform finite-family packing bound transfers to a Hausdorff limit.
The selected test sets may enter and leave stagewise subcollections; only
eventual intersection of each fixed finite family is used. -/
theorem tsum_le_of_uniform_finite_intersection_bound [l.NeBot]
    (hS : Tendsto (fun j => hausdorffEDist (Ss j) S) l (𝓝 0))
    (U : I → Set E) (hU : ∀ i, IsOpen (U i))
    (hmeet : ∀ i, (U i ∩ S).Nonempty) (w : I → ℝ≥0∞) (C : ℝ≥0∞)
    (hbound : ∀ j (F : Finset I), (∀ i ∈ F, (U i ∩ Ss j).Nonempty) →
      ∑ i ∈ F, w i ≤ C) :
    ∑' i, w i ≤ C := by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  have he : ∀ᶠ j in l, ∀ i ∈ F, (U i ∩ Ss j).Nonempty :=
    (eventually_all_finset F).mpr fun i _ =>
      eventually_inter_nonempty_of_tendsto_hausdorffEDist hS (hU i) (hmeet i)
  obtain ⟨j, hj⟩ := he.exists
  exact hbound j F hj

end Metric
