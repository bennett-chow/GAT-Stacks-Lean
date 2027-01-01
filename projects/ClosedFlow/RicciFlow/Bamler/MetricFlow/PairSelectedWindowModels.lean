/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairPastWindowModels
/-! # Uniform past-window estimates for preselected spatial models -/
universe u
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
/-- A uniformly chosen threshold controls every preselected near-minimal spatial
model on the prescribed past window, without choosing it again for each accuracy. -/
theorem exists_threshold_for_near_minimal_past_window_models (H V L : NNReal) {gap ε : ℝ}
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
        ∀ e : Metric.CommonEmbedding (P.flow.Slice ⟨s,hP.fully s.2⟩)
            (P.flow.Slice ⟨t,hP.fully t.2⟩),
          (∀ f : Metric.CommonEmbedding (P.flow.Slice ⟨s,hP.fully s.2⟩)
              (P.flow.Slice ⟨t,hP.fully t.2⟩),
          (∫⁻ y, ∫⁻ x, edist (e.left x) (e.right y)
            ∂P.flow.kernel ⟨s,hP.fully s.2⟩ ⟨t,hP.fully t.2⟩ hst y
            ∂(P.conjugate.probability ⟨t,hP.fully t.2⟩ :
              Measure (P.flow.Slice ⟨t,hP.fully t.2⟩))) ≤
          (∫⁻ y, ∫⁻ x, edist (f.left x) (f.right y)
            ∂P.flow.kernel ⟨s,hP.fully s.2⟩ ⟨t,hP.fully t.2⟩ hst y
            ∂(P.conjugate.probability ⟨t,hP.fully t.2⟩ :
              Measure (P.flow.Slice ⟨t,hP.fully t.2⟩))) +
              ENNReal.ofReal (Real.sqrt ((t : ℝ) - s))) →
          (∫⁻ y, ∫⁻ x, edist (e.left x) (e.right y)
            ∂P.flow.kernel ⟨s,hP.fully s.2⟩ ⟨t,hP.fully t.2⟩ hst y
            ∂(P.conjugate.probability ⟨t,hP.fully t.2⟩ :
              Measure (P.flow.Slice ⟨t,hP.fully t.2⟩))) ≤ ENNReal.ofReal (ε * r) := by
  obtain ⟨δ₀,hδ₀,hd⟩ := exists_nearby_models_on_past_window H V L hgap (half_pos hε)
  let δ := min δ₀ ((ε / 2) ^ 2)
  have hδ : 0 < δ := lt_min hδ₀ (sq_pos_of_pos (half_pos hε))
  refine ⟨δ,hδ,?_⟩
  intro I hI hbounded r hr b P hP s t hst hlower hupper htime hmean e hnear
  have hδle : δ ≤ δ₀ := min_le_left _ _
  obtain ⟨f,hf⟩ := hd hI hbounded hr P hP s t hst hlower hupper
    (htime.trans (mul_le_mul_of_nonneg_right hδle (sq_nonneg r)))
    (hmean.trans (mul_le_mul_of_nonneg_right hδle hr.le))
  have hsqrt : Real.sqrt ((t : ℝ) - s) ≤ (ε / 2) * r := by
    have hsq := Real.sq_sqrt (sub_nonneg.mpr hst)
    have hnonneg := Real.sqrt_nonneg ((t : ℝ) - s)
    have hb := mul_le_mul_of_nonneg_right (min_le_right δ₀ ((ε / 2) ^ 2)) (sq_nonneg r)
    have hpos : 0 < (ε / 2) * r := mul_pos (half_pos hε) hr
    nlinarith
  calc
    _ ≤ _ := hnear f
    _ ≤ ENNReal.ofReal ((ε / 2) * r) + ENNReal.ofReal ((ε / 2) * r) :=
      add_le_add hf (ENNReal.ofReal_le_ofReal hsqrt)
    _ = ENNReal.ofReal (ε * r) := by
      rw [← ENNReal.ofReal_add (mul_nonneg (half_pos hε).le hr.le)
        (mul_nonneg (half_pos hε).le hr.le)]
      congr 1
      ring
end Bamler.MetricFlowPair
