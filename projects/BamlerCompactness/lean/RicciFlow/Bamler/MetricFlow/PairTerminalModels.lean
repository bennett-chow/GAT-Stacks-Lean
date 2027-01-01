/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairCompactnessMean
import RicciFlow.Bamler.MetricFlow.NearbyCanonicalCost
/-! # Actual nearby models at a retained terminal time -/
open Set Filter TopologicalSpace MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
universe u
namespace Bamler.MetricFlowPair

/-- Terminal mass control gives actual nearby models with one threshold before all
intervals, scales and controlled pairs. No past-depth parameter is needed. -/
theorem exists_nearby_models_at_terminal (H V : NNReal) (b : ℝ → ℝ)
    (hb : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < b a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {I : Set ℝ} {r : ℝ} (_hr : 0 < r) (P : MetricFlowPair.{u} I)
        (hP : P.CompactnessBounds I H V b r) (hT : sSup I ∈ I)
        (s : I) (hs : (s : ℝ) ≤ sSup I),
        sSup I - (s : ℝ) ≤ δ * r ^ 2 →
        P.conjugate.meanDistance ⟨sSup I,hP.fully hT⟩ -
          P.conjugate.meanDistance ⟨s,hP.fully s.2⟩ ≤ δ * r →
        ∃ e : Metric.CommonEmbedding (P.flow.Slice ⟨s,hP.fully s.2⟩)
            (P.flow.Slice ⟨sSup I,hP.fully hT⟩),
          (∫⁻ y, ∫⁻ x, edist (e.left x) (e.right y)
            ∂P.flow.kernel ⟨s,hP.fully s.2⟩ ⟨sSup I,hP.fully hT⟩ hs y
            ∂(P.conjugate.probability ⟨sSup I,hP.fully hT⟩ :
              Measure (P.flow.Slice ⟨sSup I,hP.fully hT⟩))) ≤ ENNReal.ofReal (ε * r) := by
  let β : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1 := fun a =>
    ⟨min (b a) (1 / 2),lt_min (hb a a.2) (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  obtain ⟨δ,hδ,hd⟩ := MetricFlow.exists_nearby_slice_canonical_cost H V β hε
  refine ⟨δ,hδ,?_⟩
  intro I r hr P hP hT s hs htime hmean
  have hcontrol := hP.terminal hT
  apply hd P.flow hP.concentrated P.conjugate ⟨s,hP.fully s.2⟩
    ⟨sSup I,hP.fully hT⟩ hs hr _ htime hcontrol.1 hmean
  intro a _
  apply (Compactness.le_massDistribution_iff _ _ _
    (show ENNReal.ofReal (β a) ≤ 1 by
      exact (ENNReal.ofReal_le_ofReal (β a).2.2.le).trans_eq ENNReal.ofReal_one)).mpr
  apply le_trans (measure_mono _) (hcontrol.2 a ⟨a.2.1,a.2.2.le⟩)
  intro x hx
  exact hx.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))


/-- The same uniform terminal control bounds any previously chosen model whose
cost is within the square-root time error of every competitor. -/
theorem exists_threshold_for_near_minimal_terminal_models (H V : NNReal) (b : ℝ → ℝ)
    (hb : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < b a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {I : Set ℝ} {r : ℝ} (_hr : 0 < r) (P : MetricFlowPair.{u} I)
        (hP : P.CompactnessBounds I H V b r) (hT : sSup I ∈ I)
        (s : I) (hs : (s : ℝ) ≤ sSup I),
        sSup I - s ≤ δ * r ^ 2 →
        (metricMeanDistance (P.conjugate.probability ⟨sSup I,hP.fully hT⟩ :
          Measure (P.flow.Slice ⟨sSup I,hP.fully hT⟩))
          (P.conjugate.probability ⟨sSup I,hP.fully hT⟩)).toReal -
        (metricMeanDistance (P.conjugate.probability ⟨s,hP.fully s.2⟩ :
          Measure (P.flow.Slice ⟨s,hP.fully s.2⟩))
          (P.conjugate.probability ⟨s,hP.fully s.2⟩)).toReal ≤ δ * r →
        ∀ e : Metric.CommonEmbedding (P.flow.Slice ⟨s,hP.fully s.2⟩)
            (P.flow.Slice ⟨sSup I,hP.fully hT⟩),
          (∀ f : Metric.CommonEmbedding (P.flow.Slice ⟨s,hP.fully s.2⟩)
              (P.flow.Slice ⟨sSup I,hP.fully hT⟩),
          (∫⁻ y, ∫⁻ x, edist (e.left x) (e.right y)
            ∂P.flow.kernel ⟨s,hP.fully s.2⟩ ⟨sSup I,hP.fully hT⟩ hs y
            ∂(P.conjugate.probability ⟨sSup I,hP.fully hT⟩ :
              Measure (P.flow.Slice ⟨sSup I,hP.fully hT⟩))) ≤
          (∫⁻ y, ∫⁻ x, edist (f.left x) (f.right y)
            ∂P.flow.kernel ⟨s,hP.fully s.2⟩ ⟨sSup I,hP.fully hT⟩ hs y
            ∂(P.conjugate.probability ⟨sSup I,hP.fully hT⟩ :
              Measure (P.flow.Slice ⟨sSup I,hP.fully hT⟩))) +
              ENNReal.ofReal (Real.sqrt (sSup I - s))) →
          (∫⁻ y, ∫⁻ x, edist (e.left x) (e.right y)
            ∂P.flow.kernel ⟨s,hP.fully s.2⟩ ⟨sSup I,hP.fully hT⟩ hs y
            ∂(P.conjugate.probability ⟨sSup I,hP.fully hT⟩ :
              Measure (P.flow.Slice ⟨sSup I,hP.fully hT⟩))) ≤ ENNReal.ofReal (ε * r) := by
  obtain ⟨δ₀,hδ₀,hd⟩ := exists_nearby_models_at_terminal H V b hb (half_pos hε)
  let δ := min δ₀ ((ε / 2) ^ 2)
  have hδ : 0 < δ := lt_min hδ₀ (sq_pos_of_pos (half_pos hε))
  refine ⟨δ,hδ,?_⟩
  intro I r hr P hP hT s hs htime hmean e hnear
  have hδle : δ ≤ δ₀ := min_le_left _ _
  obtain ⟨f,hf⟩ := hd hr P hP hT s hs
    (htime.trans (mul_le_mul_of_nonneg_right hδle (sq_nonneg r)))
    (hmean.trans (mul_le_mul_of_nonneg_right hδle hr.le))
  have hsqrt : Real.sqrt (sSup I - s) ≤ (ε / 2) * r := by
    have hsq := Real.sq_sqrt (sub_nonneg.mpr hs)
    have hnonneg := Real.sqrt_nonneg (sSup I - s)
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
