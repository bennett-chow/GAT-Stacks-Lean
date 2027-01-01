/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.TimeContinuityAmbient
import RicciFlow.MeasureTheory.GromovWassersteinOne.AmbientCouplingMoments
/-! # Source-form simultaneous coupling convergence
The same ambient family has integrable canonical cross-distances for every
tested flow; real coupling integrals and ambient Wasserstein distances vanish.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
  Bamler
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Source-form consequence of the simultaneous ambient criterion: all canonical
cross-distances are integrable, their real integrals vanish, and so do the
ambient Wasserstein distances. The single family precedes every tested flow. -/
theorem HasSimultaneousAmbientAt.exists_integrable_couplings_tendsto
    (F : MetricFlow.{u} I) (t₀ : I) (hc : F.HasSimultaneousAmbientAt t₀) :
    ∃ (N : Set ℝ) (hNI : N ⊆ I) (_h₀N : (t₀ : ℝ) ∈ N),
      (∃ ε : ℝ, 0 < ε ∧ I ∩ Ioo ((t₀ : ℝ) - ε) ((t₀ : ℝ) + ε) ⊆ N) ∧
      ∃ e : ∀ t : ↥(N \ {(t₀ : ℝ)}),
          Metric.CommonEmbedding (F.Slice t₀) (F.Slice ⟨t, hNI t.property.1⟩),
        ∀ (J : Set ℝ) (hJI : J ⊆ I) (h₀J : (t₀ : ℝ) ∈ J)
          (μ : (F.restrict hJI).ConjugateHeatFlow),
          (∀ t, metricVariance
            (μ.probability t : Measure ((F.restrict hJI).Slice t)) (μ.probability t) ≠ ∞) →
          (∀ t : ↥((J ∩ N) \ {(t₀ : ℝ)}),
            Integrable (fun p =>
              dist ((e ⟨t, t.property.1.2, t.property.2⟩).left p.1)
                ((e ⟨t, t.property.1.2, t.property.2⟩).right p.2))
              (μ.couplingBetween (F.restrict hJI) ⟨t₀, h₀J⟩ ⟨t, t.property.1.1⟩)) ∧
          Tendsto (fun t : ↥((J ∩ N) \ {(t₀ : ℝ)}) =>
            ∫ p, dist ((e ⟨t, t.property.1.2, t.property.2⟩).left p.1)
              ((e ⟨t, t.property.1.2, t.property.2⟩).right p.2)
              ∂μ.couplingBetween (F.restrict hJI) ⟨t₀, h₀J⟩ ⟨t, t.property.1.1⟩)
            (comap (fun t : ↥((J ∩ N) \ {(t₀ : ℝ)}) => (t : ℝ)) (𝓝 (t₀ : ℝ)))
            (𝓝 0) ∧
          Tendsto (fun t : ↥((J ∩ N) \ {(t₀ : ℝ)}) =>
            wassersteinOnePrimal
              ((μ.probability ⟨t₀, h₀J⟩).map
                (e ⟨t, t.property.1.2, t.property.2⟩).left)
              ((μ.probability ⟨t, t.property.1.1⟩).map
                (e ⟨t, t.property.1.2, t.property.2⟩).right))
            (comap (fun t : ↥((J ∩ N) \ {(t₀ : ℝ)}) => (t : ℝ)) (𝓝 (t₀ : ℝ)))
            (𝓝 0) := by
  obtain ⟨N, hNI, h₀N, hnear, e, he⟩ := hc
  refine ⟨N, hNI, h₀N, hnear, e, ?_⟩
  intro J hJI h₀J μ hfin
  have hcost := he J hJI h₀J μ hfin
  refine ⟨?_, ?_, ?_⟩
  · intro t
    exact integrable_cross_dist_of_metricVariance_ne_top
      (μ.probability ⟨t₀, h₀J⟩) (μ.probability ⟨t, t.property.1.1⟩)
      (μ.couplingBetween_isCoupling (F.restrict hJI) _ _)
      (e ⟨t, t.property.1.2, t.property.2⟩).isometry_left
      (e ⟨t, t.property.1.2, t.property.2⟩).isometry_right (hfin _) (hfin _)
  · have h := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).tendsto.comp hcost
    simp only [ENNReal.toReal_zero] at h
    apply h.congr'
    apply Eventually.of_forall
    intro t
    exact (integral_cross_dist_eq_toReal
      (e ⟨t, t.property.1.2, t.property.2⟩).isometry_left
      (e ⟨t, t.property.1.2, t.property.2⟩).isometry_right _).symm
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcost
      (fun _ => bot_le)
    intro t
    exact wassersteinOnePrimal_map_le_coupling_cost
      (μ.probability ⟨t₀, h₀J⟩) (μ.probability ⟨t, t.property.1.1⟩)
      (μ.couplingBetween_isCoupling (F.restrict hJI) _ _)
      (e ⟨t, t.property.1.2, t.property.2⟩).isometry_left
      (e ⟨t, t.property.1.2, t.property.2⟩).isometry_right
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- For finite-variance conjugate measures, the real and nonnegative canonical
ambient-cost convergence assertions are equivalent. -/
theorem ConjugateHeatFlow.tendsto_integral_commonEmbedding_iff
    (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow)
    (hfin : ∀ t, metricVariance (μ.probability t : Measure (F.Slice t))
      (μ.probability t) ≠ ∞)
    {ι : Type v} (l : Filter ι) (s t : ι → I)
    (a : ∀ i, Metric.CommonEmbedding (F.Slice (s i)) (F.Slice (t i))) :
    Tendsto (fun i => ∫ p, dist ((a i).left p.1) ((a i).right p.2)
      ∂μ.couplingBetween F (s i) (t i)) l (𝓝 0) ↔
    Tendsto (fun i => ∫⁻ p, edist ((a i).left p.1) ((a i).right p.2)
      ∂μ.couplingBetween F (s i) (t i)) l (𝓝 0) := by
  have hfinite (i : ι) :
      (∫⁻ p, edist ((a i).left p.1) ((a i).right p.2)
        ∂μ.couplingBetween F (s i) (t i)) ≠ ∞ :=
    lintegral_cross_edist_ne_top_of_metricVariance_ne_top
      (μ.probability (s i)) (μ.probability (t i))
      (μ.couplingBetween_isCoupling F (s i) (t i))
      (a i).isometry_left (a i).isometry_right (hfin _) (hfin _)
  simp only [integral_cross_dist_eq_toReal (a _).isometry_left (a _).isometry_right]
  exact ENNReal.tendsto_toReal_zero_iff hfinite
end Bamler.MetricFlow
