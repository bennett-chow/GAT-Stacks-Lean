/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularChartTimeRestriction
import RicciFlow.Bamler.Spacetime.RegularPartDistance
/-! # Exact regular slice distances under open time restriction
Admissible chart times, chart costs and all finite-chain costs are transported
through the actual restriction without changing the manifold, metric or points.
The extended-distance identities include infinity and do not assume regularity
until the canonical regular-spacetime corollary. No radius loss is introduced.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology DifferentialGeometry
open scoped Manifold ContDiff ENNReal
universe u
namespace Bamler.MetricFlow
variable {I J : Set ℝ} {F : MetricFlow.{u} I}
private theorem restriction_nhds (hJI : J ⊆ I)
    (hopen : IsOpen (Subtype.val ⁻¹' J : Set I)) (t : J) :
    𝓝[J] (t : ℝ) = 𝓝[I] (t : ℝ) := by
  have hm : J ∈ 𝓝[I] (t : ℝ) := preimage_coe_mem_nhds_subtype.mp
    (hopen.mem_nhds (show (⟨t, hJI t.2⟩ : I) ∈ Subtype.val ⁻¹' J from t.2))
  simpa only [inter_eq_right.mpr hJI] using nhdsWithin_inter_of_mem' hm
/-- Admissible chart times are exactly the original admissible times in the restriction. -/
theorem RegularChart.restrictFlowTime_openTimes (c : F.RegularChart)
    (hJI : J ⊆ I) (hJ : J.OrdConnected)
    (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t) :
    (c.restrictFlowTime hJI hJ hopen hleft).openTimes = c.openTimes ∩ J := by
  ext t
  constructor
  · rintro ⟨⟨hc, ht⟩, hn⟩
    refine ⟨⟨hc, ?_⟩, ht⟩
    have h := mem_of_superset hn inter_subset_left
    exact (restriction_nhds hJI hopen ⟨t, ht⟩) ▸ h
  · rintro ⟨⟨hc, hn⟩, ht⟩
    exact ⟨⟨hc, ht⟩, inter_mem ((nhdsWithin_mono _ hJI) hn) self_mem_nhdsWithin⟩

theorem RegularChart.liftTimeRestrictionOfLeftAccumulation_openTimes
    {hJI : J ⊆ I} (c : (F.restrict hJI).RegularChart)
    (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t) :
    (c.liftTimeRestrictionOfLeftAccumulation hopen hleft).openTimes = c.openTimes := by
  ext t
  change (t ∈ c.times ∧ c.times ∈ 𝓝[I] t) ↔ (t ∈ c.times ∧ c.times ∈ 𝓝[J] t)
  constructor
  · rintro ⟨ht, hn⟩
    exact ⟨ht, (nhdsWithin_mono _ hJI) hn⟩
  · rintro ⟨ht, hn⟩
    exact ⟨ht, (restriction_nhds hJI hopen ⟨t, c.times_subset ht⟩) ▸ hn⟩

/-- The infimum of actual one-chart distances is unchanged. -/
theorem regularChartSliceEDist_restrict (hJI : J ⊆ I) (hJ : J.OrdConnected)
    (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t)
    (t : J) (x y : (F.restrict hJI).Slice t) :
    (F.restrict hJI).regularChartSliceEDist t x y =
      F.regularChartSliceEDist ⟨t, hJI t.2⟩ x y := by
  apply le_antisymm
  · refine le_iInf fun c => le_iInf fun ht => le_iInf fun a => le_iInf fun b =>
      le_iInf fun ha => le_iInf fun hb => ?_
    subst ha hb
    let c' := c.restrictFlowTime hJI hJ hopen hleft
    have ht' : (t : ℝ) ∈ c'.openTimes := by
      rw [RegularChart.restrictFlowTime_openTimes]
      exact ⟨ht, t.2⟩
    exact (F.restrict hJI).regularChartSliceEDist_le c' ht' a b
  · refine le_iInf fun c => le_iInf fun ht => le_iInf fun a => le_iInf fun b =>
      le_iInf fun ha => le_iInf fun hb => ?_
    subst ha hb
    let c' := c.liftTimeRestrictionOfLeftAccumulation hopen hleft
    have ht' : (t : ℝ) ∈ c'.openTimes := by
      rw [RegularChart.liftTimeRestrictionOfLeftAccumulation_openTimes]
      exact ht
    exact F.regularChartSliceEDist_le c' ht' a b

/-- Every finite chain has exactly the same extended cost. -/
theorem regularChainEDist_restrict (hJI : J ⊆ I) (hJ : J.OrdConnected)
    (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t)
    (t : J) (x : (F.restrict hJI).Slice t) (l : List ((F.restrict hJI).Slice t))
    (y : (F.restrict hJI).Slice t) :
    (F.restrict hJI).regularChainEDist t x l y =
      F.regularChainEDist ⟨t, hJI t.2⟩ x l y := by
  induction l generalizing x with
  | nil => exact regularChartSliceEDist_restrict hJI hJ hopen hleft t x y
  | cons z l ih =>
    simp only [regularChainEDist, regularChartSliceEDist_restrict hJI hJ hopen hleft, ih]

/-- The full regular slice distance is unchanged, including infinity and singular points. -/
theorem regularSliceEDist_restrict (hJI : J ⊆ I) (hJ : J.OrdConnected)
    (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t)
    (t : J) (x y : (F.restrict hJI).Slice t) :
    (F.restrict hJI).regularSliceEDist t x y =
      F.regularSliceEDist ⟨t, hJI t.2⟩ x y := by
  unfold regularSliceEDist
  exact iInf_congr fun l => regularChainEDist_restrict hJI hJ hopen hleft t x l y

/-- The actual canonical regular spacetimes have identical slice distances at admitted points. -/
theorem regularPartSpacetime_sliceEDist_restrict (hJI : J ⊆ I) (hJ : J.OrdConnected)
    (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hJn : J.Nontrivial)
    (hcompat : ∀ c d : F.RegularChart, c.toRegularPartChart.Compatible d.toRegularPartChart)
    (hcompatJ : ∀ c d : (F.restrict hJI).RegularChart,
      c.toRegularPartChart.Compatible d.toRegularPartChart)
    (t : J) (x y : (F.restrict hJI).Slice t)
    (hx : (⟨t, x⟩ : (F.restrict hJI).SpaceTime) ∈ (F.restrict hJI).regularPart)
    (hy : (⟨t, y⟩ : (F.restrict hJI).SpaceTime) ∈ (F.restrict hJI).regularPart) :
    let x' : F.regularPart := ⟨⟨⟨t, hJI t.2⟩, x⟩,
      (isRegularPoint_restrict_iff hJI hJ hopen hleft ⟨t, x⟩).mp hx⟩
    let y' : F.regularPart := ⟨⟨⟨t, hJI t.2⟩, y⟩,
      (isRegularPoint_restrict_iff hJI hJ hopen hleft ⟨t, y⟩).mp hy⟩
    ((F.restrict hJI).regularPartSpacetime hJ hJn hcompatJ).sliceEDist t
        ⟨⟨t, x⟩, hx⟩ ⟨⟨t, y⟩, hy⟩ =
      (F.regularPartSpacetime hI hIn hcompat).sliceEDist t x' y'  := by
  intro x' y'
  rw [regularPartSpacetime_sliceEDist]
  exact (regularSliceEDist_restrict hJI hJ hopen hleft t x y).trans
    (F.regularPartSpacetime_sliceEDist hI hIn hcompat ⟨t, hJI t.2⟩ x y x'.2 y'.2).symm

end Bamler.MetricFlow
