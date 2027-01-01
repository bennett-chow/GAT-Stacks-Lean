/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FineBallSurvival
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Compactness of physical marks that carry mass at every resolution -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
namespace BryantBlueprint.SphericalEnd

/-- In an arbitrary correspondence ambient, a sequence of marked points with
positive ball masses at all resolutions is precompact along the complete
limiting slice. The ambient itself need not be complete or separable. -/
theorem exists_compact_tracks_of_fine_ball_mass
    {Y Z : Type*} [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : ProbabilityMeasure Y) {e : Y → Z} (he : Isometry e) (ν : ℕ → ProbabilityMeasure Z)
    (hν : Tendsto ν atTop (𝓝 (μ.map e))) (a : ℕ → Z)
    (hball : ∀ r : ℝ, 0 < r → ∃ c : ℝ≥0∞, 0 < c ∧
      ∀ᶠ n in atTop, c ≤ (ν n : Measure Z) (ball (a n) r)) :
    ∃ y : ℕ → Y, IsCompact (closure (range y)) ∧
      Tendsto (fun n => dist (a n) (e (y n))) atTop (𝓝 0) := by
  classical
  obtain ⟨y, hy⟩ := exists_near_limit_points_of_fine_ball_mass μ e he.continuous.measurable
    ν hν a hball
  refine ⟨y, ?_, hy⟩
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  let r := ε/5
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨c, hc, hmass⟩ := hball r hr
  obtain ⟨b, hb, hbc⟩ := exists_between hc
  have htight : IsTightMeasureSet {(μ : Measure Y)} := isTightMeasureSet_singleton
  obtain ⟨K, hK, hμ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight b hb
  obtain ⟨T, hT, hcover⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded r hr
  let O := ⋃ t ∈ T, ball (e t) r
  let G := Oᶜ
  have hGc : IsClosed G := (isOpen_biUnion fun _ _ => isOpen_ball).isClosed_compl
  have hsmall : (μ.map e : Measure Z) G ≤ b := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply he.continuous.measurable
      hGc.measurableSet]
    refine (measure_mono ?_).trans (hμ _ (mem_singleton _))
    intro z hz hzk
    obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.mp (hcover hzk)
    exact hz (mem_iUnion₂.mpr ⟨t, ht, by simpa only [mem_ball, he.dist_eq] using hzt⟩)
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hν hGc
  have hνG := eventually_lt_of_limsup_lt ((hlim.trans hsmall).trans_lt hbc)
  have hevent : ∀ᶠ n in atTop, ∃ t ∈ T, dist (y n) t < ε := by
    filter_upwards [hmass, hνG, hy.eventually_lt_const hr] with n hn hG hyn
    by_contra! hbad
    apply (hn.trans (measure_mono (t := G) ?_)).not_gt hG
    intro z hz hzo
    obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.mp hzo
    have h := dist_triangle4 (e (y n)) (a n) z (e t)
    rw [he.dist_eq, dist_comm (e (y n)), dist_comm (a n) z] at h
    have h₁ := mem_ball.mp hz
    have h₂ := mem_ball.mp hzt
    have h₃ := hbad t ht
    dsimp [r] at *
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  refine ⟨T ∪ y '' Iio N, hT.union ((finite_lt_nat N).image y), ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n < N
  · exact mem_iUnion₂.mpr ⟨y n, Or.inr ⟨n, hn, rfl⟩, mem_ball_self hε⟩
  · obtain ⟨t, ht, hz⟩ := hN n (le_of_not_gt hn)
    exact mem_iUnion₂.mpr ⟨t, Or.inl ht, hz⟩

end BryantBlueprint.SphericalEnd
