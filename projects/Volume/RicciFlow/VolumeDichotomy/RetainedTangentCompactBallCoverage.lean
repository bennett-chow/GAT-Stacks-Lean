/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.MeasureTheory.WassersteinOne.AmbientPortmanteau
import RicciFlow.MeasureTheory.Measure.SupportConvergence
import RicciFlow.MeasureTheory.Measure.SupportClosedEmbedding

/-! # Uniform closed-row heat mass near compact subsets of a retained limit -/
noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.ProbabilityMeasure TopologicalSpace
open scoped ENNReal Topology
namespace RicciFlow.VolumeDichotomy

/-- For a fixed compact target set and radius, one lower mass bound and one row
threshold work for every center in the set. The balls are tested on the original
source measures in the same embeddings that realize the transport comparison. -/
theorem uniform_source_mass_near_compact_of_prescribed_transport
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] {Y Z : Type*}
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (source : ∀ n, X n → Z) (meas : ∀ n, Measurable (source n))
    (target : Y → Z) (iso : Isometry target) (μ : ∀ n, ProbabilityMeasure (X n))
    (ν : ProbabilityMeasure Y) (support : ν.toMeasure.support = univ)
    (cv : Tendsto (fun n => wassersteinOnePrimal ((μ n).map (source n)) (ν.map target))
      atTop (𝓝 0)) (K : Set Y) (compact : IsCompact K) (r : ℝ) (pos : 0 < r) :
    ∃ β > (0 : ℝ), ∀ᶠ n in atTop, ∀ p ∈ K,
      ENNReal.ofReal β ≤ (μ n).toMeasure (source n ⁻¹' ball (target p) r) := by
  classical
  have weak := tendsto_of_tendsto_wassersteinOnePrimal cv
  have supported (p : Y) : target p ∈ (ν.map target).toMeasure.support := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.support_map_of_isClosedEmbedding ν.toMeasure
      iso.isClosedEmbedding]
    exact ⟨p, support.symm ▸ mem_univ p, rfl⟩
  choose b positive lower using fun p =>
    exists_pos_eventually_le_measure_ball_of_tendsto weak (supported p)
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => target p) atTop (𝓝 (target p))) (half_pos pos)
  obtain ⟨A, _, finite, cover⟩ := compact.finite_cover_balls (half_pos pos)
  let : Nonempty Y := nonempty_of_isProbabilityMeasure ν.toMeasure
  obtain ⟨q, minimum⟩ := Set.exists_lower_bound_image A b finite
  refine ⟨b q, positive q, ?_⟩
  filter_upwards [(eventually_all_finite finite).mpr fun x _ => lower x] with n hn
  intro p hp
  obtain ⟨x, hx, close⟩ := mem_iUnion₂.mp (cover hp)
  have near : ball (target x) (r / 2) ⊆ ball (target p) r := by
    intro y hy
    have hpx := iso.dist_eq x p
    have hxp : dist p x < r / 2 := close
    rw [dist_comm p x] at hxp
    have triangle := dist_triangle y (target x) (target p)
    change dist y (target x) < r / 2 at hy
    change dist y (target p) < r
    linarith
  have bound := ((ENNReal.ofReal_le_ofReal (minimum x hx)).trans (hn x hx)).trans
    (measure_mono (μ := ((μ n).map (source n)).toMeasure) near)
  simpa only [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (meas n) isOpen_ball.measurableSet]
    using bound

end RicciFlow.VolumeDichotomy
