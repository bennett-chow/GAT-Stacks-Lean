/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SimultaneousAmbient
import RicciFlow.Bamler.MetricFlow.TimeContinuityWitness
/-! # The simultaneous-ambient time-continuity criterion
One neighborhood and one ambient family work for all tested time subsets.
Local nonemptiness is stated explicitly when deriving an actual witness.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
  Bamler
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Journal Theorem 4.9(e), using extended nonnegative canonical coupling costs.
One neighborhood and one family are chosen before every tested conjugate flow. -/
def HasSimultaneousAmbientAt (F : MetricFlow.{u} I) (t₀ : I) : Prop :=
  ∃ (N : Set ℝ) (hNI : N ⊆ I) (_h₀N : (t₀ : ℝ) ∈ N),
    (∃ ε : ℝ, 0 < ε ∧ I ∩ Ioo ((t₀ : ℝ) - ε) ((t₀ : ℝ) + ε) ⊆ N) ∧
    ∃ e : ∀ t : ↥(N \ {(t₀ : ℝ)}),
        Metric.CommonEmbedding (F.Slice t₀) (F.Slice ⟨t, hNI t.property.1⟩),
      ∀ (J : Set ℝ) (hJI : J ⊆ I) (h₀J : (t₀ : ℝ) ∈ J)
        (μ : (F.restrict hJI).ConjugateHeatFlow),
        (∀ t, metricVariance
          (μ.probability t : Measure ((F.restrict hJI).Slice t)) (μ.probability t) ≠ ∞) →
        Tendsto (fun t : ↥((J ∩ N) \ {(t₀ : ℝ)}) =>
          ∫⁻ p, edist ((e ⟨t, t.property.1.2, t.property.2⟩).left p.1)
            ((e ⟨t, t.property.1.2, t.property.2⟩).right p.2)
            ∂μ.couplingBetween (F.restrict hJI) ⟨t₀, h₀J⟩ ⟨t, t.property.1.1⟩)
          (comap (fun t : ↥((J ∩ N) \ {(t₀ : ℝ)}) => (t : ℝ)) (𝓝 (t₀ : ℝ)))
          (𝓝 0)

/-- Journal Theorem 4.9(b) implies (e), retaining all tested time subsets of
the original domain, even when the reference witness is only local. -/
theorem hasSimultaneousAmbientAt_of_local_fullSupport_conjugateHeatFlow
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I)
    {N : Set ℝ} (hNI : N ⊆ I) (h₀N : (t₀ : ℝ) ∈ N)
    {ε : ℝ} (hε : 0 < ε)
    (hnear : I ∩ Ioo ((t₀ : ℝ) - ε) ((t₀ : ℝ) + ε) ⊆ N)
    (ν : (F.restrict hNI).ConjugateHeatFlow)
    (hfin : ∀ T, metricVariance
      (ν.probability T : Measure ((F.restrict hNI).Slice T)) (ν.probability T) ≠ ∞)
    (hsupport : (ν.probability ⟨t₀, h₀N⟩ :
      Measure ((F.restrict hNI).Slice ⟨t₀, h₀N⟩)).support = univ)
    (hc : ContinuousAt (fun t => (metricMeanDistance
      (ν.probability t : Measure ((F.restrict hNI).Slice t))
      (ν.probability t)).toReal) ⟨t₀, h₀N⟩) :
    F.HasSimultaneousAmbientAt t₀ := by
  obtain ⟨a, ha⟩ := ν.exists_simultaneous_ambient_of_fullSupport (F.restrict hNI)
    (hF.restrict F hNI) ⟨t₀, h₀N⟩ hfin hsupport hc
  refine ⟨N, hNI, h₀N, ⟨ε, hε, hnear⟩, a, ?_⟩
  intro J hJI h₀J μ hμfin
  let L := J ∩ N
  have hLN : L ⊆ N := inter_subset_right
  let μL : ((F.restrict hNI).restrict hLN).ConjugateHeatFlow :=
    ⟨fun t => μ.probability ⟨t, t.property.1⟩,
      fun s t hst => μ.reproduction ⟨s, s.property.1⟩ ⟨t, t.property.1⟩ hst⟩
  exact ha L hLN ⟨h₀J, h₀N⟩ μL (fun t => hμfin ⟨t, t.property.1⟩)

/-- Time continuity produces the simultaneous ambient family when local
nonempty slices permit a full-support witness. -/
theorem IsTimeContinuousAt.hasSimultaneousAmbientAt
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I)
    (hsupport : F.sliceSupport t₀ = univ) {δ : ℝ} (hδ : 0 < δ)
    (hne : ∀ t : I, (t : ℝ) ∈ Ioo ((t₀ : ℝ) - δ) ((t₀ : ℝ) + δ) →
      Nonempty (F.Slice t))
    (hc : F.IsTimeContinuousAt t₀) : F.HasSimultaneousAmbientAt t₀ := by
  obtain ⟨N, hNI, h₀N, ⟨ε, hε, hnear⟩, ν, hfin, hs, hmean⟩ :=
    (F.isTimeContinuousAt_iff_exists_local_fullSupport_conjugateHeatFlow
      hF t₀ hsupport hδ hne).mp hc
  exact F.hasSimultaneousAmbientAt_of_local_fullSupport_conjugateHeatFlow
    hF t₀ hNI h₀N hε hnear ν hfin hs hmean
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- A simultaneous ambient family forces universal time continuity.
This direction requires neither concentration nor intrinsic full support. -/
theorem HasSimultaneousAmbientAt.isTimeContinuousAt
    (F : MetricFlow.{u} I) (t₀ : I) (hc : F.HasSimultaneousAmbientAt t₀) :
    F.IsTimeContinuousAt t₀ := by
  obtain ⟨N, hNI, _, ⟨r, hr, hnear⟩, e, he⟩ := hc
  intro J hJI h₀ μ hfin
  let tJ : J := ⟨t₀, h₀⟩
  let m : J → ℝ := fun t => (metricMeanDistance
    (μ.probability t : Measure ((F.restrict hJI).Slice t)) (μ.probability t)).toReal
  have hc := he J hJI h₀ μ hfin
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have hevent := hc.eventually (gt_mem_nhds
    (ENNReal.ofReal_pos.mpr (show 0 < ε / 4 by positivity)))
  obtain ⟨δ, hδ, hgood⟩ := Metric.mem_nhds_iff.mp (eventually_comap.mp hevent)
  refine ⟨min δ r, lt_min hδ hr, ?_⟩
  intro t ht
  by_cases ht₀ : (t : ℝ) = t₀
  · have htJ : t = tJ := Subtype.ext ht₀
    subst t
    simpa [tJ] using hε
  have htN : (t : ℝ) ∈ N := by
    apply hnear
    refine ⟨hJI t.property, ?_⟩
    have hd : |(t : ℝ) - t₀| < r := ht.trans_le (min_le_right δ r)
    exact ⟨by linarith [(abs_lt.mp hd).1], by linarith [(abs_lt.mp hd).2]⟩
  let i : ↥((J ∩ N) \ {(t₀ : ℝ)}) := ⟨t, ⟨t.property, htN⟩, ht₀⟩
  have hcost := hgood (ht.trans_le (min_le_left δ r)) i rfl
  have hGW := gromovWassersteinOne_le_coupling_cost
    (μ.probability tJ) (μ.probability t)
    (μ.couplingBetween_isCoupling (F.restrict hJI) tJ t)
    (e ⟨t, htN, ht₀⟩).isometry_left (e ⟨t, htN, ht₀⟩).isometry_right
  have hm := abs_sub_metricMeanDistance_toReal_le_gromovWassersteinOne
    (μ.probability tJ) (μ.probability t)
    (metricMeanDistance_ne_top_of_metricVariance_ne_top _ _ (hfin tJ))
    (metricMeanDistance_ne_top_of_metricVariance_ne_top _ _ (hfin t))
  have hbound : ENNReal.ofReal |m tJ - m t| ≤ ENNReal.ofReal (ε / 2) := by
    calc
      _ ≤ 2 * gromovWassersteinOne (μ.probability tJ) (μ.probability t) := hm
      _ ≤ 2 * ENNReal.ofReal (ε / 4) := mul_le_mul_right (hGW.trans hcost.le) 2
      _ = ENNReal.ofReal (ε / 2) := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ ε / 2)).mp hbound
  change |m t - m tJ| < ε
  rw [abs_sub_comm]
  linarith
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Qualified journal Theorem 4.9(a,e), with the existential nonemptiness
boundary stated explicitly. -/
theorem isTimeContinuousAt_iff_hasSimultaneousAmbientAt
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I)
    (hsupport : F.sliceSupport t₀ = univ) {δ : ℝ} (hδ : 0 < δ)
    (hne : ∀ t : I, (t : ℝ) ∈ Ioo ((t₀ : ℝ) - δ) ((t₀ : ℝ) + δ) →
      Nonempty (F.Slice t)) :
    F.IsTimeContinuousAt t₀ ↔ F.HasSimultaneousAmbientAt t₀ :=
  ⟨fun hc => hc.hasSimultaneousAmbientAt F hF t₀ hsupport hδ hne,
    fun hc => hc.isTimeContinuousAt F t₀⟩

/-- A local full-support variance-continuous reference produces the simultaneous
ambient family, without another support assumption on the original metric flow. -/
theorem hasSimultaneousAmbientAt_of_local_fullSupport_variance_continuous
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
    F.HasSimultaneousAmbientAt t₀ :=
  F.hasSimultaneousAmbientAt_of_local_fullSupport_conjugateHeatFlow hF t₀ hJI h₀ hε
    hnear ν hfin hsupport (ν.continuousAt_metricMeanDistance_of_variance
      (F.restrict hJI) (hF.restrict F hJI) ν hfin ⟨t₀, h₀⟩ hc)
end Bamler.MetricFlow
