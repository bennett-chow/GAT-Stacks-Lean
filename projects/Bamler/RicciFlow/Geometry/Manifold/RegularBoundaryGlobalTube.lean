/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.RegularBoundaryLocalTube
import RicciFlow.Geometry.Manifold.RegularBoundaryArea
import RicciFlow.Analysis.Integration.Measure.CompactNullPartition
import RicciFlow.Analysis.Integration.Measure.OuterThickening
import Mathlib.Data.Fintype.EquivFin

/-! # Global exterior tube control for compact C1 frontiers -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Manifold
open scoped ENNReal NNReal Topology Manifold ContDiff
namespace RicciFlow.Geometry.Manifold
open RicciFlow.Analysis.Integration.Measure

/-- Finite compact pieces with null overlaps assemble the almost-isometric
local bounds without a covering-multiplicity loss in the area coefficient.
The finite count multiplies only the freely chosen approximation error. -/
theorem HasRegularBoundary.eventually_outer_tube_volume_div_le
    {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hS : HasRegularBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 1 S)
    (hcompact : IsCompact (frontier S)) {K : ℝ≥0} (hK : 1 < K) :
    ∃ N : ℕ, ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        volume (Metric.thickening ε S \ S) / ENNReal.ofReal ε ≤
          (K : ℝ≥0∞) ^ (2 * n + 2) * Measure.euclideanHausdorffMeasure n (frontier S) +
            (N : ℝ≥0∞) * (K : ℝ≥0∞) ^ (n + 2) * ENNReal.ofReal η := by
  classical
  have hcharts (x : frontier S) := hS.exists_almost_isometric_flattening x.property hK
  choose e L V hL hV hxV hVe he hei hLip hLipi hside hfront using hcharts
  obtain ⟨U, s, hU, hcover⟩ := exists_finite_null_frontier_cover
    (Measure.euclideanHausdorffMeasure n) hcompact
    (hS.euclideanHausdorff_frontier_lt_top hcompact) V hV hxV
  let N := Fintype.card s
  let index : Fin N → frontier S := fun i => ((Fintype.equivFin s).symm i).val
  let W : Fin N → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun i => U (index i)
  have hW (i) : IsOpen (W i) := (hU (index i)).1
  have hWnull (i) : Measure.euclideanHausdorffMeasure n (frontier (W i) ∩ frontier S) = 0 :=
    (hU (index i)).2.2.2.2
  have hWcover : frontier S ⊆ ⋃ i, W i := by
    intro x hx
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨hys, hxy⟩ := mem_iUnion.mp hy
    refine mem_iUnion.mpr ⟨(Fintype.equivFin s) ⟨y, hys⟩, ?_⟩
    simpa only [W, index, Equiv.symm_apply_apply] using hxy
  obtain ⟨C, hC, hCunion, _, hsum⟩ := exists_compact_null_overlap_partition
    (Measure.euclideanHausdorffMeasure n) hcompact W hW hWnull hWcover
  have hCV (i) : C i ⊆ V (index i) := (hC i).2.2.trans (hU (index i)).2.2.2.1
  refine ⟨N, fun η hη => ?_⟩
  have hevent (i : Fin N) := eventually_outer_tube_volume_div_le_of_chart
    (e (index i)) (L (index i)) (hL (index i)) (hV (index i)) (hVe (index i))
    (hC i).1 (hC i).2.1 (hCV i) (zero_lt_one.trans hK)
    (hLip (index i)) (hLipi (index i)) (hside (index i)) (hfront (index i)) hη
  have hall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ i : Fin N,
      volume (Metric.thickening ε (C i) \ S) / ENNReal.ofReal ε ≤
        (K : ℝ≥0∞) ^ (2 * n + 2) * Measure.euclideanHausdorffMeasure n (C i) +
          (K : ℝ≥0∞) ^ (n + 2) * ENNReal.ofReal η :=
    eventually_all.mpr hevent
  filter_upwards [hall, self_mem_nhdsWithin] with ε hε hεpos
  have hε0 : ENNReal.ofReal ε ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hεpos
  have hcov : Metric.thickening ε S \ S ⊆ ⋃ i, Metric.thickening ε (C i) \ S := by
    intro x hx
    have hh := outer_thickening_subset_iUnion C (by rw [hCunion]) ε hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hh
    exact mem_iUnion.mpr ⟨i, hi, hx.2⟩
  apply (ENNReal.div_le_iff hε0 ENNReal.ofReal_ne_top).mpr
  calc
    _ ≤ volume (⋃ i, Metric.thickening ε (C i) \ S) := measure_mono hcov
    _ ≤ ∑ i, volume (Metric.thickening ε (C i) \ S) := by
      simpa only [tsum_fintype] using measure_iUnion_le (fun i => Metric.thickening ε (C i) \ S)
    _ ≤ ∑ i, (((K : ℝ≥0∞) ^ (2 * n + 2) * Measure.euclideanHausdorffMeasure n (C i) +
        (K : ℝ≥0∞) ^ (n + 2) * ENNReal.ofReal η) * ENNReal.ofReal ε) :=
      Finset.sum_le_sum fun i _ => (ENNReal.div_le_iff hε0 ENNReal.ofReal_ne_top).mp (hε i)
    _ = _ := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end RicciFlow.Geometry.Manifold
