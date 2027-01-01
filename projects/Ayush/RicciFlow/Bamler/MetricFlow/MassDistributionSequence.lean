/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.MassDistribution
import RicciFlow.Bamler.Compactness.MassDistributionClass
import RicciFlow.Bamler.Compactness.ClassMembership
/-! # Uniform mass control from a sequence of future times -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
  Bamler
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
/-- A positive sequence of future time gaps tending to zero gives one positive mass bound
chosen before every flow, measure, time and spatial scale. -/
theorem exists_massDistribution_lower_bound_of_future_sequence (H V : ℝ≥0)
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hlim : Tendsto τ atTop (𝓝 0)) :
    ∃ b : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1,
      ∀ {I : Set ℝ} (F : MetricFlow I) (_hF : F.IsHConcentrated H)
        (μ : F.ConjugateHeatFlow) (s : I) {r : ℝ} (_hr : 0 < r),
        (∀ n, ∃ t : I, (t : ℝ) - s = τ n * r ^ 2 ∧
          metricVariance (μ.probability t : Measure (F.Slice t)) (μ.probability t) ≤
            ENNReal.ofReal ((V : ℝ) * r ^ 2)) →
        ∀ ε : Ioo (0 : ℝ) 1, ENNReal.ofReal (b ε) ≤
          Bamler.Compactness.massDistribution (μ.probability s) r ε := by
  have hsmall (ε : Ioo (0 : ℝ) 1) : ∃ n, 8 * τ n * (H : ℝ) ≤ (ε : ℝ) ^ 3 := by
    have ht : Tendsto (fun n => 8 * τ n * (H : ℝ)) atTop (𝓝 0) := by
      simpa using (hlim.const_mul 8).mul_const (H : ℝ)
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (pow_pos ε.property.1 3))).exists
    exact ⟨n, hn.le⟩
  choose n hn using hsmall
  let b : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1 := fun ε =>
    ⟨(1 / 2 : ℝ) * gaussianProfile (-Real.sqrt (8 * V / ((ε : ℝ) * τ (n ε)))),
      mul_pos (by norm_num) (gaussianProfile_mem_Ioo _).1,
      by linarith [(gaussianProfile_mem_Ioo
        (-Real.sqrt (8 * V / ((ε : ℝ) * τ (n ε))))).2]⟩
  refine ⟨b, ?_⟩
  intro I F hF μ s r hr hfuture ε
  obtain ⟨t, htime, hV⟩ := hfuture (n ε)
  have h := μ.massDistribution_ge_gaussian F hF s t (hτ _) ε.property.1
    ε.property.2.le hr htime (hn ε) hV
  simpa only [b, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat] using h
end Bamler.MetricFlow

namespace Bamler.MetricFlow
/-- The full compact-class consequence of journal Proposition 4.1: one lower-bound function
works uniformly for all flows and scales with the prescribed future-time sequence. -/
theorem exists_compact_class_of_future_sequence (H V : ℝ≥0)
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hlim : Tendsto τ atTop (𝓝 0)) :
    ∃ b : ℝ → ℝ, (∀ ε ∈ Ioc (0 : ℝ) 1, 0 < b ε ∧ b ε ≤ 1) ∧
      ∀ {r : ℝ}, 0 < r →
        IsCompact (Bamler.Compactness.metricMeasureClass.{u} r V b) ∧
        ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (_hF : F.IsHConcentrated H)
          (μ : F.ConjugateHeatFlow) (s : I),
          metricVariance (μ.probability s : Measure (F.Slice s)) (μ.probability s) ≤
            ENNReal.ofReal ((V : ℝ) * r ^ 2) →
          (∀ n, ∃ t : I, (t : ℝ) - s = τ n * r ^ 2 ∧
            metricVariance (μ.probability t : Measure (F.Slice t)) (μ.probability t) ≤
              ENNReal.ofReal ((V : ℝ) * r ^ 2)) →
          MetricMeasureSpace.ofProbabilityMeasure (μ.probability s) ∈
            Bamler.Compactness.metricMeasureClass r V b := by
  classical
  obtain ⟨b₀, hb₀⟩ := exists_massDistribution_lower_bound_of_future_sequence H V τ hτ hlim
  let b : ℝ → ℝ := fun ε => if h : ε ∈ Ioo (0 : ℝ) 1 then b₀ ⟨ε, h⟩ else 1 / 2
  have hb (ε : ℝ) : 0 < b ε ∧ b ε ≤ 1 := by
    dsimp [b]
    split_ifs with h
    · exact ⟨(b₀ ⟨ε, h⟩).property.1, (b₀ ⟨ε, h⟩).property.2.le⟩
    · norm_num
  refine ⟨b, fun ε _ => hb ε, ?_⟩
  intro r hr
  refine ⟨Bamler.Compactness.isCompact_metricMeasureClass hr V b (fun ε _ => (hb ε).1), ?_⟩
  intro I F hF μ s hV hfuture
  apply Bamler.Compactness.mem_metricMeasureClass_of_hasVarianceMassBounds
  apply (Bamler.Compactness.hasVarianceMassBounds_iff_massDistribution
    (μ.probability s) r V b (fun ε _ => (hb ε).2)).mpr
  refine ⟨hV, ?_⟩
  intro ε hε
  rcases hε.2.eq_or_lt with heq | hlt
  · subst ε
    rw [Bamler.Compactness.massDistribution_one]
    simpa using ENNReal.ofReal_le_ofReal (hb 1).2
  · have hmem : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε.1, hlt⟩
    simpa only [b, dite_eq_left hmem] using hb₀ F hF μ s hr hfuture ⟨ε, hmem⟩
end Bamler.MetricFlow
