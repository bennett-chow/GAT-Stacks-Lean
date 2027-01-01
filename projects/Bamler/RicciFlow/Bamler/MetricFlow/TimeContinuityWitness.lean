/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ContinuityTransfer
import RicciFlow.Bamler.MetricFlow.TimeContinuityLocal
import RicciFlow.Bamler.MetricFlow.ConjugateWitness
import RicciFlow.Bamler.MetricFlow.MeanDistanceContinuity
/-! # A local full-support witness for time continuity
The exact arbitrary-time-subset quantifiers are retained. The converse direction
uses explicit local nonemptiness to construct the witness. This closes journal
Theorem 4.9(a,b,c) and the implication (f), with that source boundary recorded.
The simultaneous ambient family in clause (e) is a separate result.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
  Bamler
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- A full-support conjugate flow on the whole time domain tests the universal
time-continuity condition, including every restricted time domain. -/
theorem isTimeContinuousAt_of_fullSupport_conjugateHeatFlow
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (ν : F.ConjugateHeatFlow) (t₀ : I)
    (hfin : ∀ T, metricVariance (ν.probability T : Measure (F.Slice T))
      (ν.probability T) ≠ ∞)
    (hsupport : (ν.probability t₀ : Measure (F.Slice t₀)).support = univ)
    (hc : ContinuousAt (fun t => (metricMeanDistance
      (ν.probability t : Measure (F.Slice t)) (ν.probability t)).toReal) t₀) :
    F.IsTimeContinuousAt t₀ := by
  intro J hJI h₀ μ hμfin
  let νJ : (F.restrict hJI).ConjugateHeatFlow :=
    ⟨fun t => ν.probability ⟨t, hJI t.property⟩,
      fun s t hst => ν.reproduction ⟨s, hJI s.property⟩ ⟨t, hJI t.property⟩ hst⟩
  apply νJ.continuousAt_mean_of_other_fullSupport (F.restrict hJI)
    (hF.restrict F hJI) μ ⟨t₀, h₀⟩
    (fun T => hfin ⟨T, hJI T.property⟩) hμfin hsupport
  have hcJ := hc.tendsto.comp ((continuous_inclusion hJI).tendsto ⟨t₀, h₀⟩)
  exact hcJ

end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Journal Theorem 4.9(b) implies (a): one local full-support witness is sufficient.
Every tested conjugate heat flow retains its own arbitrary time domain. -/
theorem isTimeContinuousAt_of_local_fullSupport_conjugateHeatFlow
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I)
    {J : Set ℝ} (hJI : J ⊆ I) (h₀ : (t₀ : ℝ) ∈ J)
    {ε : ℝ} (hε : 0 < ε)
    (hnear : I ∩ Ioo ((t₀ : ℝ) - ε) ((t₀ : ℝ) + ε) ⊆ J)
    (ν : (F.restrict hJI).ConjugateHeatFlow)
    (hfin : ∀ T, metricVariance
      (ν.probability T : Measure ((F.restrict hJI).Slice T)) (ν.probability T) ≠ ∞)
    (hsupport : (ν.probability ⟨t₀, h₀⟩ :
      Measure ((F.restrict hJI).Slice ⟨t₀, h₀⟩)).support = univ)
    (hc : ContinuousAt (fun t => (metricMeanDistance
      (ν.probability t : Measure ((F.restrict hJI).Slice t))
      (ν.probability t)).toReal) ⟨t₀, h₀⟩) :
    F.IsTimeContinuousAt t₀ := by
  apply IsTimeContinuousAt.of_restrict_of_mem_nhds F hJI t₀ h₀
  · have hn := (continuous_subtype_val.tendsto t₀).eventually
      (Ioo_mem_nhds (show (t₀ : ℝ) - ε < t₀ by linarith)
        (show (t₀ : ℝ) < t₀ + ε by linarith))
    exact hn.mono fun t ht => hnear ⟨t.property, ht⟩
  · exact (F.restrict hJI).isTimeContinuousAt_of_fullSupport_conjugateHeatFlow
      (hF.restrict F hJI) ν ⟨t₀, h₀⟩ hfin hsupport hc
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Journal Theorem 4.9(a,b), with the local nonemptiness needed to produce the
existential witness explicit. Nonempty slices on the whole domain suffice. -/
theorem isTimeContinuousAt_iff_exists_local_fullSupport_conjugateHeatFlow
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
        ContinuousAt (fun t => (metricMeanDistance
          (ν.probability t : Measure ((F.restrict hJI).Slice t))
          (ν.probability t)).toReal) ⟨t₀, h₀⟩ := by
  constructor
  · intro hc
    obtain ⟨J, hJI, h₀, hnear, ν, hfin, hs⟩ :=
      F.exists_local_fullSupport_finiteVariance_conjugateHeatFlow_of_local_nonempty
        hF t₀ hsupport hδ hne
    exact ⟨J, hJI, h₀, hnear, ν, hfin, hs, hc J hJI h₀ ν hfin⟩
  · rintro ⟨J, hJI, h₀, ⟨ε, hε, hnear⟩, ν, hfin, hs, hc⟩
    exact F.isTimeContinuousAt_of_local_fullSupport_conjugateHeatFlow
      hF t₀ hJI h₀ hε hnear ν hfin hs hc

/-- Journal Theorem 4.9(f) implies (a): variance continuity of one local
full-support witness suffices for universal time continuity. -/
theorem isTimeContinuousAt_of_local_fullSupport_variance_continuous
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I)
    {J : Set ℝ} (hJI : J ⊆ I) (h₀ : (t₀ : ℝ) ∈ J)
    {ε : ℝ} (hε : 0 < ε)
    (hnear : I ∩ Ioo ((t₀ : ℝ) - ε) ((t₀ : ℝ) + ε) ⊆ J)
    (ν : (F.restrict hJI).ConjugateHeatFlow)
    (hfin : ∀ T, metricVariance
      (ν.probability T : Measure ((F.restrict hJI).Slice T)) (ν.probability T) ≠ ∞)
    (hsupport : (ν.probability ⟨t₀, h₀⟩ :
      Measure ((F.restrict hJI).Slice ⟨t₀, h₀⟩)).support = univ)
    (hc : ContinuousAt (fun t => (metricVariance
      (ν.probability t : Measure ((F.restrict hJI).Slice t))
      (ν.probability t)).toReal) ⟨t₀, h₀⟩) :
    F.IsTimeContinuousAt t₀ :=
  F.isTimeContinuousAt_of_local_fullSupport_conjugateHeatFlow hF t₀ hJI h₀ hε
    hnear ν hfin hsupport (ν.continuousAt_metricMeanDistance_of_variance
      (F.restrict hJI) (hF.restrict F hJI) ν hfin ⟨t₀, h₀⟩ hc)
end Bamler.MetricFlow
