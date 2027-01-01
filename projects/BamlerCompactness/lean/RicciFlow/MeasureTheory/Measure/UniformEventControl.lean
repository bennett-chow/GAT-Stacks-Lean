/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.TightnessCriterion
import RicciFlow.MeasureTheory.Measure.CouplingConvergence
import Mathlib.MeasureTheory.Measure.Support
/-! # Tightness and support from uniform small-event control -/
universe u v w
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology
namespace MeasureTheory.ProbabilityMeasure
variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
/-- Uniform eventual small-event control transfers tightness between probability sequences. -/
theorem isTightMeasureSet_of_eventually_uniform_event_control
    [SecondCountableTopology Z] [CompleteSpace Z]
    (μn νn : ℕ → ProbabilityMeasure Z)
    (hμ : IsTightMeasureSet (range fun n => (μn n : Measure Z)))
    (hcontrol : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ᶠ n in atTop,
      ∀ A : Set Z, MeasurableSet A → (μn n : Measure Z) A < δ →
        (νn n : Measure Z) A ≤ ENNReal.ofReal ε) :
    IsTightMeasureSet (range fun n => (νn n : Measure Z)) := by
  apply isTight_of_eventually_measure_compl_thickening_le
  intro ε hε
  obtain ⟨δ, hδ, hδcontrol⟩ := hcontrol ε hε
  obtain ⟨δ', hδ'pos, hδ'lt⟩ := exists_between hδ
  obtain ⟨K, hK, hKm⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hμ δ' hδ'pos
  refine ⟨K, hK, ?_⟩
  filter_upwards [hδcontrol] with n hn
  apply hn _ (Metric.isOpen_thickening.measurableSet.compl)
  exact ((measure_mono (compl_subset_compl.mpr (Metric.self_subset_thickening hε K))).trans
    (hKm _ (mem_range_self n))).trans_lt hδ'lt

omit [MetricSpace Z] [BorelSpace Z] in
/-- Uniform small-event control transfers vanishing event masses, even when the event varies. -/
theorem tendsto_event_zero_of_eventually_uniform_event_control
    {ι : Type*} {l : Filter ι} (μn νn : ι → ProbabilityMeasure Z)
    (hcontrol : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ᶠ n in l,
      ∀ A : Set Z, MeasurableSet A → (μn n : Measure Z) A < δ →
        (νn n : Measure Z) A ≤ ENNReal.ofReal ε)
    (A : ι → Set Z) (hA : ∀ n, MeasurableSet (A n))
    (hzero : Tendsto (fun n => (μn n : Measure Z) (A n)) l (𝓝 0)) :
    Tendsto (fun n => (νn n : Measure Z) (A n)) l (𝓝 0) := by
  apply (ENNReal.tendsto_toReal_zero_iff (fun n => measure_ne_top _ _)).mp
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le ENNReal.toReal_nonneg
  · intro ε hε
    obtain ⟨δ, hδ, hc⟩ := hcontrol (ε / 2) (by positivity)
    filter_upwards [hc, hzero.eventually (gt_mem_nhds hδ)] with n hn hsmall
    have hle := hn (A n) (hA n) hsmall
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 2)] at hr
    linarith

/-- Weak limits preserve support inclusion under uniform eventual event control. -/
theorem support_subset_of_tendsto_of_eventually_uniform_event_control
    {ι : Type*} {l : Filter ι} [l.NeBot]
    (μn νn : ι → ProbabilityMeasure Z) {μ ν : ProbabilityMeasure Z}
    (hμ : Tendsto μn l (𝓝 μ)) (hν : Tendsto νn l (𝓝 ν))
    (hcontrol : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ᶠ n in l,
      ∀ A : Set Z, MeasurableSet A → (μn n : Measure Z) A < δ →
        (νn n : Measure Z) A ≤ ENNReal.ofReal ε) :
    (ν : Measure Z).support ⊆ (μ : Measure Z).support := by
  intro x hx
  by_contra hnot
  obtain ⟨r, hr, hnull⟩ := Metric.nhds_basis_closedBall.notMem_measureSupport.mp hnot
  have hfront : (μ : Measure Z) (frontier (Metric.closedBall x r)) = 0 := by
    apply measure_mono_null _ hnull
    exact frontier_subset_closure.trans (by rw [Metric.isClosed_closedBall.closure_eq])
  have hmzero : Tendsto (fun n => (μn n : Measure Z) (Metric.closedBall x r)) l (𝓝 0) := by
    simpa only [hnull] using tendsto_measure_of_null_frontier_of_tendsto' hμ hfront
  have hnzero := tendsto_event_zero_of_eventually_uniform_event_control μn νn hcontrol
    (fun _ => Metric.closedBall x r) (fun _ => Metric.isClosed_closedBall.measurableSet) hmzero
  have hballzero : Tendsto (fun n => (νn n : Measure Z) (Metric.ball x r)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnzero
      (fun _ => bot_le) (fun _ => measure_mono Metric.ball_subset_closedBall)
  have hle := (le_liminf_measure_open_of_tendsto hν Metric.isOpen_ball).trans_eq
    hballzero.liminf_eq
  have hpos := (Measure.mem_support_iff_forall x).mp hx _ (Metric.ball_mem_nhds x hr)
  exact not_lt_of_ge hle hpos
end MeasureTheory.ProbabilityMeasure
