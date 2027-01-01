/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin
import RicciFlow.Bamler.MetricFlow.PairConvergenceCompact
import RicciFlow.Bamler.MetricFlow.ComparisonReindex
import RicciFlow.MeasureTheory.WassersteinOne.AmbientPortmanteau
import RicciFlow.Bamler.MetricFlow.ChangeOfBasepointCompact
/-! # Strict approximation of points and the moving-ball portmanteau bound
Two steps in the proof of journal Theorem 6.19, for probabilities at one embedded time converging
strictly within a correspondence (journal Definition 6.12) in arbitrary Borel metric ambients:
when the limit probability has full support, every point of the limit slice is the limit of points
of the source slices converging strictly within the correspondence; and the open-ball
portmanteau bound (6.26) holds for balls around strictly converging points, at the cost of an
arbitrarily small enlargement of the radius. Convergence of metric flow pairs on compact
time-intervals passes to subsequences in the reindexed correspondence.
-/
open Set Function MeasureTheory MeasureTheory.ProbabilityMeasure Filter Metric
open scoped ENNReal Topology
universe u v
namespace Bamler.MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A : Set ℝ}
  (C : Correspondence.{u, v} F A)

/-- The embedded measure of an ambient ball around an embedded point is the measure of the ball
of the same radius in the slice. -/
theorem map_embedding_ball {T : ℝ} {o : Option ℕ} (hT : T ∈ C.times o)
    (μ : ProbabilityMeasure ((F o).Slice ⟨T, C.subset_domain o hT⟩))
    (y : (F o).Slice ⟨T, C.subset_domain o hT⟩) (ρ : ℝ) :
    (μ.map (C.embedding o ⟨T, hT⟩) : Measure (C.Space ⟨T, C.subset_ambient o hT⟩))
        (ball (C.embedding o ⟨T, hT⟩ y) ρ) =
      (μ : Measure ((F o).Slice ⟨T, C.subset_domain o hT⟩)) (ball y ρ) := by
  rw [toMeasure_map, Measure.map_apply (C.measurable_embedding o ⟨T, hT⟩) measurableSet_ball,
    (C.isometry_embedding o ⟨T, hT⟩).preimage_ball]

/-- Journal (6.26) for strictly converging points: if probabilities at an embedded time converge
strictly within the correspondence and points there converge strictly to `y none`, every value
below the limit mass of the `ρ`-ball around `y none` is eventually exceeded by the source masses
of the `ρ'`-balls around `y (some n)`, for any `ρ' > ρ`. -/
theorem eventually_lt_measure_ball_of_strictlyConvergesWithin {T : ℝ}
    (hT : ∀ o, T ∈ C.times o)
    (μ : ∀ o, ProbabilityMeasure ((F o).Slice ⟨T, C.subset_domain o (hT o)⟩))
    (hμ : C.StrictlyConvergesWithin hT μ) (y : ∀ o, (F o).Slice ⟨T, C.subset_domain o (hT o)⟩)
    (hy : Tendsto (fun n => C.embedding (some n) ⟨T, hT (some n)⟩ (y (some n))) atTop
      (𝓝 (C.embedding none ⟨T, hT none⟩ (y none)))) {ρ ρ' : ℝ} (hρ : ρ < ρ') {c : ℝ≥0∞}
    (hc : c < (μ none : Measure ((F none).Slice ⟨T, C.subset_domain none (hT none)⟩))
      (ball (y none) ρ)) :
    ∀ᶠ n in atTop, c < (μ (some n) : Measure ((F (some n)).Slice
      ⟨T, C.subset_domain (some n) (hT (some n))⟩)) (ball (y (some n)) ρ') := by
  rw [← C.map_embedding_ball (hT none)] at hc
  have hμ' : Tendsto (fun n => wassersteinOnePrimal
      ((μ (some n)).map (C.embedding (some n) ⟨T, hT (some n)⟩))
      ((μ none).map (C.embedding none ⟨T, hT none⟩))) atTop (𝓝 0) := hμ
  have hev := eventually_lt_measure_of_tendsto_wassersteinOnePrimal hμ' isOpen_ball hc
  filter_upwards [hev, (tendsto_iff_dist_tendsto_zero.mp hy).eventually_lt_const
    (sub_pos.mpr hρ)] with n hn hd
  rw [← C.map_embedding_ball (hT (some n))]
  refine hn.trans_le (measure_mono (ball_subset_ball' ?_))
  rw [dist_comm]
  linarith

/-- The choice of the points `yᵢ` in journal Theorem 6.19: if probabilities at an embedded time
converge strictly within the correspondence and the limit probability has full support, every
point of the limit slice is the limit of source points converging strictly within the
correspondence. -/
theorem exists_tendsto_embedding_of_strictlyConvergesWithin {T : ℝ}
    (hT : ∀ o, T ∈ C.times o)
    (μ : ∀ o, ProbabilityMeasure ((F o).Slice ⟨T, C.subset_domain o (hT o)⟩))
    (hμ : C.StrictlyConvergesWithin hT μ)
    (hfull : (μ none : Measure ((F none).Slice ⟨T, C.subset_domain none (hT none)⟩)).support =
      univ)
    (x : (F none).Slice ⟨T, C.subset_domain none (hT none)⟩) :
    ∃ y : ∀ n, (F (some n)).Slice ⟨T, C.subset_domain (some n) (hT (some n))⟩,
      Tendsto (fun n => C.embedding (some n) ⟨T, hT (some n)⟩ (y n)) atTop
        (𝓝 (C.embedding none ⟨T, hT none⟩ x)) := by
  classical
  set p := C.embedding none ⟨T, hT none⟩ x
  let R (n : ℕ) : Set (C.Space ⟨T, C.subset_ambient (some n) (hT (some n))⟩) :=
    range (C.embedding (some n) ⟨T, hT (some n)⟩)
  have hR (n : ℕ) : (R n).Nonempty := by
    obtain ⟨w⟩ := (μ (some n)).nonempty
    exact ⟨_, mem_range_self w⟩
  have hex (n : ℕ) : ∃ w, dist p (C.embedding (some n) ⟨T, hT (some n)⟩ w) <
      infDist p (R n) + 1 / ((n : ℝ) + 1) := by
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := (infDist_lt_iff (hR n)).mp
      (lt_add_of_pos_right (infDist p (R n)) (Nat.one_div_pos_of_nat (n := n)))
    exact ⟨w, hw⟩
  choose y hy using hex
  have hμ' : Tendsto (fun n => wassersteinOnePrimal
      ((μ (some n)).map (C.embedding (some n) ⟨T, hT (some n)⟩))
      ((μ none).map (C.embedding none ⟨T, hT none⟩))) atTop (𝓝 0) := hμ
  have hinf : Tendsto (fun n => infDist p (R n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    have hpos : (0 : ℝ≥0∞) < (μ none : Measure _) (ball x η) :=
      (Measure.mem_support_iff_forall x).mp (hfull ▸ mem_univ x) _ (ball_mem_nhds x hη)
    rw [← C.map_embedding_ball (hT none)] at hpos
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (eventually_lt_measure_of_tendsto_wassersteinOnePrimal hμ' isOpen_ball hpos)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    rw [toMeasure_map, Measure.map_apply (C.measurable_embedding _ _) measurableSet_ball] at h1
    obtain ⟨w, hw⟩ := nonempty_of_measure_ne_zero h1.ne'
    have hw' : dist p (C.embedding (some n) ⟨T, hT (some n)⟩ w) < η := by
      rw [dist_comm]
      exact hw
    rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]
    exact (infDist_le_dist_of_mem (mem_range_self w)).trans_lt hw'
  have hle (n : ℕ) : dist (C.embedding (some n) ⟨T, hT (some n)⟩ (y n)) p ≤
      infDist p (R n) + 1 / ((n : ℝ) + 1) := by
    rw [dist_comm]
    exact (hy n).le
  have hsum : Tendsto (fun n : ℕ => infDist p (R n) + 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := hinf.add tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [add_zero] at this
  refine ⟨y, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  exact squeeze_zero (fun _ => dist_nonneg) hle hsum
end Bamler.MetricFlow.Correspondence
