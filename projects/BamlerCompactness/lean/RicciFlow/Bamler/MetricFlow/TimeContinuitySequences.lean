/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Order.OneSidedModulus
import RicciFlow.Bamler.MetricFlow.MeanDistanceContinuity
import RicciFlow.Bamler.MetricFlow.TimeContinuityWitness
/-! # The sequence criterion for metric-flow time continuity
Journal Theorem 4.9(d), with sequences required precisely on sides that
accumulate at the reference time. Arbitrary real time subsets are retained.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Convergence of changing metric-measure slices controls their independent
mean distances along any filter. -/
theorem ConjugateHeatFlow.tendsto_mean_of_tendsto_gromovWassersteinOne
    (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow) (t₀ : I)
    (hfin : ∀ t, metricMeanDistance (μ.probability t : Measure (F.Slice t))
      (μ.probability t) ≠ ∞)
    {ι : Type*} (l : Filter ι) (s : ι → I)
    (hGW : Tendsto (fun i => gromovWassersteinOne (μ.probability (s i)) (μ.probability t₀))
      l (𝓝 0)) :
    Tendsto (fun i => (metricMeanDistance (μ.probability (s i) : Measure (F.Slice (s i)))
      (μ.probability (s i))).toReal) l
      (𝓝 (metricMeanDistance (μ.probability t₀ : Measure (F.Slice t₀))
        (μ.probability t₀)).toReal) := by
  let m : I → ℝ := fun t =>
    (metricMeanDistance (μ.probability t : Measure (F.Slice t)) (μ.probability t)).toReal
  have hbound : ∀ i, ENNReal.ofReal |m (s i) - m t₀| ≤
      2 * gromovWassersteinOne (μ.probability (s i)) (μ.probability t₀) :=
    fun i => abs_sub_metricMeanDistance_toReal_le_gromovWassersteinOne _ _
      (hfin (s i)) (hfin t₀)
  have hupper : Tendsto (fun i => 2 * gromovWassersteinOne
      (μ.probability (s i)) (μ.probability t₀)) l (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (ENNReal.continuous_const_mul
        (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).tendsto 0 |>.comp hGW
  have hdist := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ => bot_le) hbound
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hreal := (ENNReal.tendsto_toReal_zero_iff (fun _ => ENNReal.ofReal_ne_top)).mpr hdist
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _), Real.dist_eq, m] using hreal
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- A finite-variance conjugate flow has continuous mean exactly when GW1
converges along one approaching sequence from each non-isolated side. -/
theorem ConjugateHeatFlow.continuousAt_mean_iff_sequences_gromovWassersteinOne
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow) (t₀ : I)
    (hfin : ∀ t, metricVariance (μ.probability t : Measure (F.Slice t))
      (μ.probability t) ≠ ∞) :
    ContinuousAt (fun t => (metricMeanDistance
      (μ.probability t : Measure (F.Slice t)) (μ.probability t)).toReal) t₀ ↔
      HasLeftConvergentSequence
        (fun t => gromovWassersteinOne (μ.probability t) (μ.probability t₀)) t₀ 0 ∧
      HasRightConvergentSequence
        (fun t => gromovWassersteinOne (μ.probability t) (μ.probability t₀)) t₀ 0 := by
  let m : I → ℝ := fun t =>
    (metricMeanDistance (μ.probability t : Measure (F.Slice t)) (μ.probability t)).toReal
  have hmfin (t : I) := metricMeanDistance_ne_top_of_metricVariance_ne_top _ _ (hfin t)
  constructor
  · intro hc
    have hGW := μ.tendsto_gromovWassersteinOne_of_continuousAt_mean F hF t₀ hfin hc
    have hl : comap (fun t : I => (t : ℝ)) (𝓝[<] (t₀ : ℝ)) ≤ 𝓝 t₀ := by
      rw [nhds_subtype]
      exact comap_mono nhdsWithin_le_nhds
    have hr : comap (fun t : I => (t : ℝ)) (𝓝[>] (t₀ : ℝ)) ≤ 𝓝 t₀ := by
      rw [nhds_subtype]
      exact comap_mono nhdsWithin_le_nhds
    exact ⟨(hGW.mono_left hl).hasLeftConvergentSequence,
      (hGW.mono_left hr).hasRightConvergentSequence⟩
  · rintro ⟨hl, hr⟩
    have hleft : HasLeftConvergentSequence m t₀ (m t₀) := by
      rcases hl with hl | ⟨s, hs, hst, hsG⟩
      · exact Or.inl hl
      · exact Or.inr ⟨s, hs, hst,
          μ.tendsto_mean_of_tendsto_gromovWassersteinOne F t₀ hmfin atTop s hsG⟩
    have hright : HasRightConvergentSequence m t₀ (m t₀) := by
      rcases hr with hr | ⟨s, hs, hst, hsG⟩
      · exact Or.inl hr
      · exact Or.inr ⟨s, hs, hst,
          μ.tendsto_mean_of_tendsto_gromovWassersteinOne F t₀ hmfin atTop s hsG⟩
    apply (continuousAt_iff_sequences_of_order_modulus m
      (fun r => Real.sqrt ((H : ℝ) * r)) ?_ ?_ ?_ ?_ t₀).mpr ⟨hleft, hright⟩
    · intro a b hab
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hab H.coe_nonneg)
    · exact (continuousAt_const.mul continuousAt_id).sqrt
    · simp
    · intro s t hst
      exact μ.metricMeanDistance_toReal_le_add F hF μ s t hst (hfin t)
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Corrected sequence clause of journal Theorem 4.9: use one strict approaching
sequence from each side that actually accumulates at the reference time. -/
theorem isTimeContinuousAt_iff_exists_local_fullSupport_sequences
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I)
    (hsupport : F.sliceSupport t₀ = univ) {δ : ℝ} (hδ : 0 < δ)
    (hne : ∀ t : I, (t : ℝ) ∈ Ioo ((t₀ : ℝ) - δ) ((t₀ : ℝ) + δ) →
      Nonempty (F.Slice t)) :
    F.IsTimeContinuousAt t₀ ↔
    ∃ (J : Set ℝ) (hJI : J ⊆ I) (h₀ : (t₀ : ℝ) ∈ J),
      (∃ ε : ℝ, 0 < ε ∧ I ∩ Ioo ((t₀ : ℝ) - ε) ((t₀ : ℝ) + ε) ⊆ J) ∧
      ∃ ν : (F.restrict hJI).ConjugateHeatFlow,
        (∀ t, metricVariance
          (ν.probability t : Measure ((F.restrict hJI).Slice t)) (ν.probability t) ≠ ∞) ∧
        (ν.probability ⟨t₀, h₀⟩ :
          Measure ((F.restrict hJI).Slice ⟨t₀, h₀⟩)).support = univ ∧
        HasLeftConvergentSequence
          (fun t => gromovWassersteinOne (ν.probability t) (ν.probability ⟨t₀, h₀⟩))
          ⟨t₀, h₀⟩ 0 ∧
        HasRightConvergentSequence
          (fun t => gromovWassersteinOne (ν.probability t) (ν.probability ⟨t₀, h₀⟩))
          ⟨t₀, h₀⟩ 0 := by
  rw [F.isTimeContinuousAt_iff_exists_local_fullSupport_conjugateHeatFlow
    hF t₀ hsupport hδ hne]
  constructor
  · rintro ⟨J, hJI, h₀, hnear, ν, hfin, hs, hc⟩
    exact ⟨J, hJI, h₀, hnear, ν, hfin, hs,
      (ν.continuousAt_mean_iff_sequences_gromovWassersteinOne (F.restrict hJI)
        (hF.restrict F hJI) ⟨t₀, h₀⟩ hfin).mp hc⟩
  · rintro ⟨J, hJI, h₀, hnear, ν, hfin, hs, hl, hr⟩
    exact ⟨J, hJI, h₀, hnear, ν, hfin, hs,
      (ν.continuousAt_mean_iff_sequences_gromovWassersteinOne (F.restrict hJI)
        (hF.restrict F hJI) ⟨t₀, h₀⟩ hfin).mpr ⟨hl, hr⟩⟩
end Bamler.MetricFlow
