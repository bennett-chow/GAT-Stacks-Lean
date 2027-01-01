/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairPastWindowControl
import RicciFlow.Bamler.MetricFlow.NearbyCanonicalCost
/-! # Actual nearby-slice models on a prescribed past window -/
universe u
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
/-- Uniform actual nearby-slice spatial models on a prescribed past window.
The threshold is chosen before all intervals, scales, profiles and pairs. -/
theorem exists_nearby_models_on_past_window (H V L : NNReal) {gap ε : ℝ}
    (hgap : 0 < gap) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {I : Set ℝ} (_hI : OrdConnected I) (_hbounded : BddAbove I)
        {r : ℝ} (_hr : 0 < r) {b : ℝ → ℝ} (P : MetricFlowPair.{u} I)
        (hP : P.CompactnessBounds I H V b r) (s t : I) (hst : s ≤ t),
        sSup I - (L : ℝ) * r ^ 2 ≤ t → (t : ℝ) ≤ sSup I - gap * r ^ 2 →
        (t : ℝ) - s ≤ δ * r ^ 2 →
        (metricMeanDistance (P.conjugate.probability ⟨t,hP.fully t.2⟩ :
          Measure (P.flow.Slice ⟨t,hP.fully t.2⟩))
          (P.conjugate.probability ⟨t,hP.fully t.2⟩)).toReal -
        (metricMeanDistance (P.conjugate.probability ⟨s,hP.fully s.2⟩ :
          Measure (P.flow.Slice ⟨s,hP.fully s.2⟩))
          (P.conjugate.probability ⟨s,hP.fully s.2⟩)).toReal ≤ δ * r →
        ∃ e : Metric.CommonEmbedding (P.flow.Slice ⟨s,hP.fully s.2⟩)
            (P.flow.Slice ⟨t,hP.fully t.2⟩),
          (∫⁻ y, ∫⁻ x, edist (e.left x) (e.right y)
            ∂P.flow.kernel ⟨s,hP.fully s.2⟩ ⟨t,hP.fully t.2⟩ hst y
            ∂(P.conjugate.probability ⟨t,hP.fully t.2⟩ :
              Measure (P.flow.Slice ⟨t,hP.fully t.2⟩))) ≤ ENNReal.ofReal (ε * r) := by
  obtain ⟨β,hβ⟩ := exists_uniform_past_window_control H V L hgap
  obtain ⟨δ,hδ,hd⟩ := MetricFlow.exists_nearby_slice_canonical_cost H (V + H * L) β hε
  refine ⟨δ,hδ,?_⟩
  intro I hI hbounded r hr b P hP s t hst hlower hupper htime hmean
  obtain ⟨hvar,hmass⟩ := hβ hI hbounded hr P hP t hlower hupper
  exact hd P.flow hP.concentrated P.conjugate ⟨s,hP.fully s.2⟩
    ⟨t,hP.fully t.2⟩ hst hr (fun a _ => hmass a) htime hvar hmean
end Bamler.MetricFlowPair
