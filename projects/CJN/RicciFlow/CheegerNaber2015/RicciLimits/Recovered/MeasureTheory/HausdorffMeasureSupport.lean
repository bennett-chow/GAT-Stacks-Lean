/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.MeasureTheory.HausdorffMeasureLimit
import Mathlib.MeasureTheory.Measure.Support

/-! Lower ball masses and full support for measured Hausdorff limits. -/
noncomputable section
open Set Metric Filter Topology TopologicalSpace
open scoped NNReal ENNReal
namespace MeasureTheory.FiniteMeasure

/-- Uniform lower mass on source balls passes to slightly larger closed balls
centered at every point of the actual Hausdorff limit. -/
theorem closedBall_lower_bound_of_tendsto_hausdorff
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {F : ℕ → NonemptyCompacts Z} {L : NonemptyCompacts Z}
    (hF : Tendsto F atTop (𝓝 L)) {μs : ℕ → FiniteMeasure Z}
    {μ : FiniteMeasure Z} (hμ : Tendsto μs atTop (𝓝 μ))
    {r R : ℝ} (hrR : r < R) {c : ℝ≥0∞}
    (hbound : ∀ᶠ n in atTop, ∀ x ∈ (F n : Set Z), c ≤ (μs n : Measure Z) (ball x r))
    {p : Z} (hp : p ∈ (L : Set Z)) : c ≤ (μ : Measure Z) (closedBall p R) := by
  have hnear : ∀ᶠ n in atTop, dist (F n) L < R - r :=
    (tendsto_iff_dist_tendsto_zero.mp hF).eventually (Iio_mem_nhds (sub_pos.mpr hrR))
  have hev : ∀ᶠ n in atTop, c ≤ (μs n : Measure Z) (closedBall p R) := by
    filter_upwards [hnear, hbound] with n hn hbn
    obtain ⟨x, hx, hxp⟩ := exists_dist_lt_of_hausdorffDist_lt' hp hn
      (hausdorffEDist_ne_top_of_nonempty_of_bounded
        (F n).nonempty L.nonempty (F n).isCompact.isBounded L.isCompact.isBounded)
    apply (hbn x hx).trans (measure_mono ?_)
    intro y hy
    have hyx : dist y x < r := hy
    change dist y p ≤ R
    have htri := dist_triangle y x p
    linarith
  calc
    c ≤ atTop.liminf (fun n => (μs n : Measure Z) (closedBall p R)) :=
      le_liminf_of_le (by isBoundedDefault) hev
    _ ≤ atTop.limsup (fun n => (μs n : Measure Z) (closedBall p R)) := liminf_le_limsup
    _ ≤ _ := limsup_measure_closed_le_of_tendsto hμ isClosed_closedBall

/-- Uniformly positive lower masses at every scale make the weak measure
limit have support exactly equal to the compact Hausdorff limit. -/
theorem support_eq_of_tendsto_hausdorff_of_ball_lower_bounds
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {F : ℕ → NonemptyCompacts Z} {L : NonemptyCompacts Z}
    (hF : Tendsto F atTop (𝓝 L)) {μs : ℕ → FiniteMeasure Z}
    {μ : FiniteMeasure Z} (hμ : Tendsto μs atTop (𝓝 μ))
    (hmass : ∀ n, (μs n : Measure Z) (F n : Set Z) = (μs n : Measure Z) univ)
    (hbound : ∀ r : ℝ, 0 < r → ∃ c : ℝ≥0∞, 0 < c ∧
      ∀ᶠ n in atTop, ∀ x ∈ (F n : Set Z), c ≤ (μs n : Measure Z) (ball x r)) :
    (μ : Measure Z).support = (L : Set Z) := by
  apply Set.Subset.antisymm
  · apply Measure.support_subset_of_isClosed L.isCompact.isClosed
    have hm := measure_eq_mass_of_tendsto_hausdorff hF hμ hmass
    change (μ : Measure Z) (L : Set Z)ᶜ = 0
    rw [measure_compl L.isCompact.measurableSet (measure_ne_top _ _), hm, tsub_self]
  · intro p hp
    apply (Measure.mem_support_iff_forall p).mpr
    intro U hU
    obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨c, hc, hb⟩ := hbound (R / 4) (by positivity)
    have hclosed := closedBall_lower_bound_of_tendsto_hausdorff hF hμ
      (show R / 4 < R / 2 by linarith) hb hp
    exact (hc.trans_le hclosed).trans_le
      (measure_mono ((closedBall_subset_ball (half_lt_self hR)).trans hRU))
end MeasureTheory.FiniteMeasure

namespace MeasureTheory.ProbabilityMeasure

/-- In a common compact isometric realization, uniform positive masses of
source balls identify the support of the weak limit with the Hausdorff limit. -/
theorem support_eq_of_isometric_realization
    (X : ℕ → Type*) [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, Nonempty (X n)] [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ n, X n → Z) (he : ∀ n, Isometry (e n))
    (μs : ∀ n, ProbabilityMeasure (X n)) {μ : ProbabilityMeasure Z}
    {L : NonemptyCompacts Z}
    (hL : Tendsto (fun n => hausdorffDist (range (e n)) (L : Set Z)) atTop (𝓝 0))
    (hμ : Tendsto (fun n => (μs n).map (e n)) atTop (𝓝 μ))
    (hbound : ∀ r : ℝ, 0 < r → ∃ c : ℝ≥0∞, 0 < c ∧
      ∀ᶠ n in atTop, ∀ x : X n, c ≤ (μs n : Measure (X n)) (ball x r)) :
    (μ : Measure Z).support = (L : Set Z) := by
  let F (n : ℕ) : NonemptyCompacts Z :=
    ⟨⟨range (e n), isCompact_range (he n).continuous⟩, range_nonempty _⟩
  have hF : Tendsto F atTop (𝓝 L) := tendsto_iff_dist_tendsto_zero.mpr hL
  apply FiniteMeasure.support_eq_of_tendsto_hausdorff_of_ball_lower_bounds hF
    ((tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).mp hμ)
  · intro n
    change ((μs n).map (e n) : Measure Z) (range (e n)) =
      ((μs n).map (e n) : Measure Z) univ
    rw [measure_univ, map_apply' _ (he n).continuous.measurable.aemeasurable
      (isCompact_range (he n).continuous).measurableSet]
    simp
  · intro r hr
    obtain ⟨c, hc, hb⟩ := hbound r hr
    refine ⟨c, hc, ?_⟩
    filter_upwards [hb] with n hn
    rintro z ⟨x, rfl⟩
    change c ≤ ((μs n).map (e n) : Measure Z) (ball (e n x) r)
    rw [map_apply' _ (he n).continuous.measurable.aemeasurable measurableSet_ball]
    have hpre : e n ⁻¹' ball (e n x) r = ball x r := by
      ext y
      simp only [mem_preimage, mem_ball, (he n).dist_eq]
    rw [hpre]
    exact hn x
end MeasureTheory.ProbabilityMeasure
