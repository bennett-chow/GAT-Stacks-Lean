/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.EventMassTransferUniform
import RicciFlow.MeasureTheory.Measure.SupportThickeningUniform
/-! # Local mass transfer between conjugate heat flows
Future-time Gaussian transfer and fixed-time support inclusion give one local
tolerance, whether or not the time domain has a point after the reference time.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
  Bamler
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Near a reference time from the future, support inclusion at that time gives
uniform transfer of small complementary mass after a fixed positive thickening. -/
theorem ConjugateHeatFlow.exists_pos_eventually_compl_thickening_bound_of_other
    (F : MetricFlow.{u} I) (ν μ : F.ConjugateHeatFlow) (t₀ : I)
    (hsupport : (μ.probability t₀ : Measure (F.Slice t₀)).support ⊆
      (ν.probability t₀ : Measure (F.Slice t₀)).support)
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in 𝓝 t₀, t₀ ≤ t →
      ∀ W : Set (F.Slice t), IsClosed W →
      (ν.probability t : Measure (F.Slice t)) Wᶜ ≤ ENNReal.ofReal δ →
      (μ.probability t : Measure (F.Slice t)) (Metric.thickening η W)ᶜ <
        ENNReal.ofReal ε := by
  by_cases hfuture : ∃ T : I, t₀ < T
  · obtain ⟨T, hT⟩ := hfuture
    let τ : ℝ := ((T : ℝ) - t₀) / 2
    have hτ : 0 < τ := by dsimp [τ]; exact half_pos (sub_pos.mpr hT)
    obtain ⟨δ, hδ, hb⟩ := ν.exists_pos_event_bound_of_other F μ T hτ hε
    refine ⟨δ, hδ, ?_⟩
    have hlim := (tendsto_const_nhds (x := (T : ℝ))).sub
      (continuous_subtype_val.tendsto t₀)
    have hnear := hlim.eventually (lt_mem_nhds
      (show τ < (T : ℝ) - t₀ by dsimp [τ]; have hTr : (t₀ : ℝ) < T := hT; linarith))
    filter_upwards [hnear] with t ht
    intro _ W hW hsmall
    have htT : t < T := by
      change (t : ℝ) < T
      exact sub_pos.mp (hτ.trans ht)
    exact (measure_mono (compl_subset_compl.mpr
      (Metric.self_subset_thickening hη W))).trans_lt
      (hb t htT ht.le Wᶜ hW.measurableSet.compl hsmall)
  · obtain ⟨δ, hδ, hb⟩ := exists_pos_compl_thickening_bound_of_support_subset
      (μ.probability t₀ : Measure (F.Slice t₀)) (ν.probability t₀) hsupport hη hε
    refine ⟨δ, hδ, Eventually.of_forall ?_⟩
    intro t ht W _ hsmall
    have heq : t = t₀ := le_antisymm (le_of_not_gt (fun h => hfuture ⟨t, h⟩)) ht
    subst t
    exact hb W hsmall
end Bamler.MetricFlow
