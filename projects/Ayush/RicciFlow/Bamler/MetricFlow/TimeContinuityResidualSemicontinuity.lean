/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.TimeContinuitySequences
import RicciFlow.Topology.Order.SubtypeOneSidedContinuity
/-! # One-sided continuity and the one-sequence criterion
Journal Remark 4.8, after Definition 4.7.

* Past or future continuity at `t₀` holds exactly when the mean distance (4.19) of every
  admissible conjugate heat flow is continuous at `t₀` from the left or from the right.
  This holds for every metric flow. "Left/right semi-continuity" is read as one-sided
  continuity, as in the last step of the proof of Theorem 4.9.
* For an `H`-concentrated flow,
  `limsup_{t ↗ t₀} ∫∫ d_t ≤ ∫∫ d_{t₀} ≤ liminf_{t ↘ t₀} ∫∫ d_t`. This follows from journal
  Lemma 4.2 (the almost monotonicity of the mean distance, which needs concentration). It is
  stated with extended nonnegative values, so no boundedness side conditions are needed.
* Hence, for an `H`-concentrated flow, (4.20) along one sequence from each accumulating side
  suffices for continuity, and along one sequence from the left (right) for past (future)
  continuity. A side that does not accumulate at `t₀` needs no sequence.
* For an `H`-concentrated flow, past continuity is also equivalent to lower semicontinuity
  from the left, and future continuity to upper semicontinuity from the right.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}

/-- Journal Remark 4.8, past half of the first sentence: past continuity is left continuity
of the mean distance of every admissible conjugate heat flow. No concentration is used. -/
theorem isPastContinuousAt_iff_forall_continuousWithinAt (F : MetricFlow.{u} I) (t₀ : I) :
    F.IsPastContinuousAt t₀ ↔
      ∀ (J : Set ℝ) (hJI : J ⊆ I) (h₀ : (t₀ : ℝ) ∈ J)
        (μ : (F.restrict hJI).ConjugateHeatFlow),
        (∀ t, metricVariance
          (μ.probability t : Measure ((F.restrict hJI).Slice t)) (μ.probability t) ≠ ∞) →
        ContinuousWithinAt (fun t : J => (metricMeanDistance
          (μ.probability t : Measure ((F.restrict hJI).Slice t)) (μ.probability t)).toReal)
          {t | (t : ℝ) ≤ t₀} ⟨t₀, h₀⟩ := by
  constructor
  · intro hpast J hJI h₀ μ hfin
    let JL := J ∩ Iic (t₀ : ℝ)
    have hL : JL ⊆ I ∩ Iic (t₀ : ℝ) := fun x hx => ⟨hJI hx.1, hx.2⟩
    let μL : ((F.restrict inter_subset_left).restrict hL).ConjugateHeatFlow :=
      ⟨fun t => μ.probability ⟨t, t.property.1⟩,
        fun s t hst => μ.reproduction ⟨s, s.property.1⟩ ⟨t, t.property.1⟩ hst⟩
    have hcL := hpast JL hL ⟨h₀, (show (t₀ : ℝ) ≤ t₀ from le_rfl)⟩ μL
      (fun t => hfin ⟨t, t.property.1⟩)
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hgood⟩ := Metric.continuousAt_iff.mp hcL ε hε
    refine ⟨δ, hδ, fun {t} ht hdist => ?_⟩
    exact hgood (x := (⟨t, t.property, ht⟩ : JL)) hdist
  · intro h J hJP h₀ μ hfin
    let μ' : (F.restrict (hJP.trans inter_subset_left)).ConjugateHeatFlow :=
      ⟨fun t => μ.probability t, fun s t hst => μ.reproduction s t hst⟩
    have hw := h J (hJP.trans inter_subset_left) h₀ μ' hfin
    have huniv : {t : J | (t : ℝ) ≤ t₀} = univ :=
      eq_univ_of_forall fun t => (hJP t.property).2
    rw [huniv, continuousWithinAt_univ] at hw
    exact hw

/-- Journal Remark 4.8, future half of the first sentence: future continuity is right
continuity of the mean distance of every admissible conjugate heat flow. -/
theorem isFutureContinuousAt_iff_forall_continuousWithinAt (F : MetricFlow.{u} I) (t₀ : I) :
    F.IsFutureContinuousAt t₀ ↔
      ∀ (J : Set ℝ) (hJI : J ⊆ I) (h₀ : (t₀ : ℝ) ∈ J)
        (μ : (F.restrict hJI).ConjugateHeatFlow),
        (∀ t, metricVariance
          (μ.probability t : Measure ((F.restrict hJI).Slice t)) (μ.probability t) ≠ ∞) →
        ContinuousWithinAt (fun t : J => (metricMeanDistance
          (μ.probability t : Measure ((F.restrict hJI).Slice t)) (μ.probability t)).toReal)
          {t | (t₀ : ℝ) ≤ t} ⟨t₀, h₀⟩ := by
  constructor
  · intro hfut J hJI h₀ μ hfin
    let JR := J ∩ Ici (t₀ : ℝ)
    have hR : JR ⊆ I ∩ Ici (t₀ : ℝ) := fun x hx => ⟨hJI hx.1, hx.2⟩
    let μR : ((F.restrict inter_subset_left).restrict hR).ConjugateHeatFlow :=
      ⟨fun t => μ.probability ⟨t, t.property.1⟩,
        fun s t hst => μ.reproduction ⟨s, s.property.1⟩ ⟨t, t.property.1⟩ hst⟩
    have hcR := hfut JR hR ⟨h₀, (show (t₀ : ℝ) ≤ t₀ from le_rfl)⟩ μR
      (fun t => hfin ⟨t, t.property.1⟩)
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hgood⟩ := Metric.continuousAt_iff.mp hcR ε hε
    refine ⟨δ, hδ, fun {t} ht hdist => ?_⟩
    exact hgood (x := (⟨t, t.property, ht⟩ : JR)) hdist
  · intro h J hJP h₀ μ hfin
    let μ' : (F.restrict (hJP.trans inter_subset_left)).ConjugateHeatFlow :=
      ⟨fun t => μ.probability t, fun s t hst => μ.reproduction s t hst⟩
    have hw := h J (hJP.trans inter_subset_left) h₀ μ' hfin
    have huniv : {t : J | (t₀ : ℝ) ≤ t} = univ :=
      eq_univ_of_forall fun t => (hJP t.property).2
    rw [huniv, continuousWithinAt_univ] at hw
    exact hw

end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}

/-- The concentration error `√(H |t - t₀|)` vanishes as `t → t₀`. -/
theorem tendsto_concentration_error (H : ℝ≥0) (t₀ : ℝ) {S : Set ℝ} (l : Filter S)
    (hl : Tendsto (fun t : S => (t : ℝ)) l (𝓝 t₀)) :
    Tendsto (fun t : S => ENNReal.ofReal ((H : ℝ) * |(t : ℝ) - t₀|) ^ (1 / (2 : ℝ))) l
      (𝓝 0) := by
  have h0 : Tendsto (fun t : S => (H : ℝ) * |(t : ℝ) - t₀|) l (𝓝 0) := by
    have := ((hl.sub (tendsto_const_nhds (x := t₀))).abs).const_mul (H : ℝ)
    simpa only [sub_self, abs_zero, mul_zero] using this
  have h2 : Tendsto (fun t : S => ENNReal.ofReal ((H : ℝ) * |(t : ℝ) - t₀|)) l (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h0
  have h1 := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0 |>.comp h2
  simpa only [Function.comp_def,
    ENNReal.zero_rpow_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)] using h1

/-- Journal Remark 4.8, left inequality of the display: for a concentrated flow, the mean
distance is upper semicontinuous from the left. Infinite values are allowed. -/
theorem ConjugateHeatFlow.limsup_left_metricMeanDistance_le
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow) (t₀ : I) :
    limsup (fun t => metricMeanDistance (μ.probability t : Measure (F.Slice t))
        (μ.probability t)) (comap (fun t : I => (t : ℝ)) (𝓝[<] (t₀ : ℝ))) ≤
      metricMeanDistance (μ.probability t₀ : Measure (F.Slice t₀)) (μ.probability t₀) := by
  let l := comap (fun t : I => (t : ℝ)) (𝓝[<] (t₀ : ℝ))
  let M : I → ℝ≥0∞ := fun t =>
    metricMeanDistance (μ.probability t : Measure (F.Slice t)) (μ.probability t)
  change limsup M l ≤ M t₀
  by_cases hl : l = ⊥
  · rw [hl, limsup_bot]
    exact bot_le
  have : l.NeBot := ⟨hl⟩
  have hlt : ∀ᶠ t : I in l, t < t₀ := tendsto_comap.eventually self_mem_nhdsWithin
  have hval : Tendsto (fun t : I => (t : ℝ)) l (𝓝 (t₀ : ℝ)) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have herr := tendsto_concentration_error H t₀ l hval
  have hupper : Tendsto (fun t : I =>
      M t₀ + ENNReal.ofReal ((H : ℝ) * |(t : ℝ) - t₀|) ^ (1 / (2 : ℝ))) l (𝓝 (M t₀)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := M t₀)).add herr
  calc
    limsup M l ≤ limsup (fun t : I =>
        M t₀ + ENNReal.ofReal ((H : ℝ) * |(t : ℝ) - t₀|) ^ (1 / (2 : ℝ))) l := by
      refine limsup_le_limsup ?_
      filter_upwards [hlt] with t ht
      have h := μ.metricMeanDistance_le_add F hF μ t t₀ ht.le
      rwa [abs_of_neg (sub_neg.mpr (show (t : ℝ) < t₀ from ht)), neg_sub]
    _ = M t₀ := hupper.limsup_eq

/-- Journal Remark 4.8, right inequality of the display: for a concentrated flow, the mean
distance is lower semicontinuous from the right. Infinite values are allowed. -/
theorem ConjugateHeatFlow.metricMeanDistance_le_liminf_right
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow) (t₀ : I) :
    metricMeanDistance (μ.probability t₀ : Measure (F.Slice t₀)) (μ.probability t₀) ≤
      liminf (fun t => metricMeanDistance (μ.probability t : Measure (F.Slice t))
        (μ.probability t)) (comap (fun t : I => (t : ℝ)) (𝓝[>] (t₀ : ℝ))) := by
  let l := comap (fun t : I => (t : ℝ)) (𝓝[>] (t₀ : ℝ))
  let M : I → ℝ≥0∞ := fun t =>
    metricMeanDistance (μ.probability t : Measure (F.Slice t)) (μ.probability t)
  change M t₀ ≤ liminf M l
  by_cases hl : l = ⊥
  · rw [hl, liminf_bot]
    exact le_top
  have : l.NeBot := ⟨hl⟩
  have hgt : ∀ᶠ t : I in l, t₀ < t := tendsto_comap.eventually self_mem_nhdsWithin
  have hval : Tendsto (fun t : I => (t : ℝ)) l (𝓝 (t₀ : ℝ)) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have herr := tendsto_concentration_error H t₀ l hval
  have hlower : Tendsto (fun t : I =>
      M t₀ - ENNReal.ofReal ((H : ℝ) * |(t : ℝ) - t₀|) ^ (1 / (2 : ℝ))) l (𝓝 (M t₀)) := by
    simpa only [tsub_zero] using
      ENNReal.Tendsto.sub (tendsto_const_nhds (x := M t₀)) herr (Or.inr ENNReal.zero_ne_top)
  calc
    M t₀ = liminf (fun t : I =>
        M t₀ - ENNReal.ofReal ((H : ℝ) * |(t : ℝ) - t₀|) ^ (1 / (2 : ℝ))) l :=
      hlower.liminf_eq.symm
    _ ≤ liminf M l := by
      refine liminf_le_liminf ?_
      filter_upwards [hgt] with t ht
      have h := μ.metricMeanDistance_le_add F hF μ t₀ t ht.le
      rw [abs_of_pos (sub_pos.mpr (show (t₀ : ℝ) < t from ht))]
      exact tsub_le_iff_right.mpr h

end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}

/-- For one finite-variance conjugate heat flow on a concentrated flow, convergence of the
mean distance from the left is witnessed by one strict left sequence. -/
theorem ConjugateHeatFlow.tendsto_left_mean_iff_hasLeftConvergentSequence
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow) (t₀ : I)
    (hfin : ∀ t, metricVariance (μ.probability t : Measure (F.Slice t))
      (μ.probability t) ≠ ∞) :
    Tendsto (fun t => (metricMeanDistance
        (μ.probability t : Measure (F.Slice t)) (μ.probability t)).toReal)
      (comap (fun t : I => (t : ℝ)) (𝓝[<] (t₀ : ℝ)))
      (𝓝 (metricMeanDistance (μ.probability t₀ : Measure (F.Slice t₀))
        (μ.probability t₀)).toReal) ↔
      HasLeftConvergentSequence (fun t => (metricMeanDistance
        (μ.probability t : Measure (F.Slice t)) (μ.probability t)).toReal) t₀
        (metricMeanDistance (μ.probability t₀ : Measure (F.Slice t₀))
          (μ.probability t₀)).toReal := by
  refine ⟨Tendsto.hasLeftConvergentSequence, ?_⟩
  rintro (hl | ⟨u, hu, hut, huf⟩)
  · rw [hl]
    exact tendsto_bot
  · refine tendsto_left_of_sequence_of_order_modulus _ (fun r => Real.sqrt ((H : ℝ) * r))
      ?_ ?_ (by simp) ?_ t₀ u hu hut huf
    · intro a b hab
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hab H.coe_nonneg)
    · exact (continuousAt_const.mul continuousAt_id).sqrt
    · intro s t hst
      exact μ.metricMeanDistance_toReal_le_add F hF μ s t hst (hfin t)

/-- For one finite-variance conjugate heat flow on a concentrated flow, convergence of the
mean distance from the right is witnessed by one strict right sequence. -/
theorem ConjugateHeatFlow.tendsto_right_mean_iff_hasRightConvergentSequence
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow) (t₀ : I)
    (hfin : ∀ t, metricVariance (μ.probability t : Measure (F.Slice t))
      (μ.probability t) ≠ ∞) :
    Tendsto (fun t => (metricMeanDistance
        (μ.probability t : Measure (F.Slice t)) (μ.probability t)).toReal)
      (comap (fun t : I => (t : ℝ)) (𝓝[>] (t₀ : ℝ)))
      (𝓝 (metricMeanDistance (μ.probability t₀ : Measure (F.Slice t₀))
        (μ.probability t₀)).toReal) ↔
      HasRightConvergentSequence (fun t => (metricMeanDistance
        (μ.probability t : Measure (F.Slice t)) (μ.probability t)).toReal) t₀
        (metricMeanDistance (μ.probability t₀ : Measure (F.Slice t₀))
          (μ.probability t₀)).toReal := by
  refine ⟨Tendsto.hasRightConvergentSequence, ?_⟩
  rintro (hr | ⟨u, hu, hut, huf⟩)
  · rw [hr]
    exact tendsto_bot
  · refine tendsto_right_of_sequence_of_order_modulus _ (fun r => Real.sqrt ((H : ℝ) * r))
      ?_ ?_ (by simp) ?_ t₀ u hu hut huf
    · intro a b hab
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hab H.coe_nonneg)
    · exact (continuousAt_const.mul continuousAt_id).sqrt
    · intro s t hst
      exact μ.metricMeanDistance_toReal_le_add F hF μ s t hst (hfin t)

/-- For one finite-variance conjugate heat flow on a concentrated flow, convergence from the
left is lower semicontinuity from the left. The upper bound is automatic. -/
theorem ConjugateHeatFlow.tendsto_left_mean_iff_eventually_lt
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow) (t₀ : I)
    (hfin : ∀ t, metricVariance (μ.probability t : Measure (F.Slice t))
      (μ.probability t) ≠ ∞) :
    Tendsto (fun t => (metricMeanDistance
        (μ.probability t : Measure (F.Slice t)) (μ.probability t)).toReal)
      (comap (fun t : I => (t : ℝ)) (𝓝[<] (t₀ : ℝ)))
      (𝓝 (metricMeanDistance (μ.probability t₀ : Measure (F.Slice t₀))
        (μ.probability t₀)).toReal) ↔
      ∀ a < (metricMeanDistance (μ.probability t₀ : Measure (F.Slice t₀))
          (μ.probability t₀)).toReal,
        ∀ᶠ t in comap (fun t : I => (t : ℝ)) (𝓝[<] (t₀ : ℝ)),
          a < (metricMeanDistance (μ.probability t : Measure (F.Slice t))
            (μ.probability t)).toReal := by
  let m : I → ℝ := fun t =>
    (metricMeanDistance (μ.probability t : Measure (F.Slice t)) (μ.probability t)).toReal
  let l := comap (fun t : I => (t : ℝ)) (𝓝[<] (t₀ : ℝ))
  change Tendsto m l (𝓝 (m t₀)) ↔ ∀ a < m t₀, ∀ᶠ t in l, a < m t
  refine ⟨fun h => (tendsto_order.mp h).1, fun h => tendsto_order.mpr ⟨h, ?_⟩⟩
  intro b hb
  have hlt : ∀ᶠ t : I in l, t < t₀ := tendsto_comap.eventually self_mem_nhdsWithin
  have hval : Tendsto (fun t : I => (t : ℝ)) l (𝓝 (t₀ : ℝ)) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hz : Tendsto (fun t : I => Real.sqrt ((H : ℝ) * ((t₀ : ℝ) - t))) l (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (t₀ : ℝ))).sub hval).const_mul (H : ℝ)
    simpa only [sub_self, mul_zero, Real.sqrt_zero] using h.sqrt
  have hup : Tendsto (fun t : I => m t₀ + Real.sqrt ((H : ℝ) * ((t₀ : ℝ) - t))) l
      (𝓝 (m t₀)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := m t₀)).add hz
  filter_upwards [(tendsto_order.mp hup).2 b hb, hlt] with t htb htt
  exact lt_of_le_of_lt (μ.metricMeanDistance_toReal_le_add F hF μ t t₀ htt.le (hfin t₀)) htb

/-- For one finite-variance conjugate heat flow on a concentrated flow, convergence from the
right is upper semicontinuity from the right. The lower bound is automatic. -/
theorem ConjugateHeatFlow.tendsto_right_mean_iff_eventually_lt
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow) (t₀ : I)
    (hfin : ∀ t, metricVariance (μ.probability t : Measure (F.Slice t))
      (μ.probability t) ≠ ∞) :
    Tendsto (fun t => (metricMeanDistance
        (μ.probability t : Measure (F.Slice t)) (μ.probability t)).toReal)
      (comap (fun t : I => (t : ℝ)) (𝓝[>] (t₀ : ℝ)))
      (𝓝 (metricMeanDistance (μ.probability t₀ : Measure (F.Slice t₀))
        (μ.probability t₀)).toReal) ↔
      ∀ b > (metricMeanDistance (μ.probability t₀ : Measure (F.Slice t₀))
          (μ.probability t₀)).toReal,
        ∀ᶠ t in comap (fun t : I => (t : ℝ)) (𝓝[>] (t₀ : ℝ)),
          (metricMeanDistance (μ.probability t : Measure (F.Slice t))
            (μ.probability t)).toReal < b := by
  let m : I → ℝ := fun t =>
    (metricMeanDistance (μ.probability t : Measure (F.Slice t)) (μ.probability t)).toReal
  let l := comap (fun t : I => (t : ℝ)) (𝓝[>] (t₀ : ℝ))
  change Tendsto m l (𝓝 (m t₀)) ↔ ∀ b > m t₀, ∀ᶠ t in l, m t < b
  refine ⟨fun h => (tendsto_order.mp h).2, fun h => tendsto_order.mpr ⟨?_, h⟩⟩
  intro a ha
  have hgt : ∀ᶠ t : I in l, t₀ < t := tendsto_comap.eventually self_mem_nhdsWithin
  have hval : Tendsto (fun t : I => (t : ℝ)) l (𝓝 (t₀ : ℝ)) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hz : Tendsto (fun t : I => Real.sqrt ((H : ℝ) * ((t : ℝ) - t₀))) l (𝓝 0) := by
    have h := (hval.sub (tendsto_const_nhds (x := (t₀ : ℝ)))).const_mul (H : ℝ)
    simpa only [sub_self, mul_zero, Real.sqrt_zero] using h.sqrt
  have hlow : Tendsto (fun t : I => m t₀ - Real.sqrt ((H : ℝ) * ((t : ℝ) - t₀))) l
      (𝓝 (m t₀)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := m t₀)).sub hz
  filter_upwards [(tendsto_order.mp hlow).1 a ha, hgt] with t hat htt
  have hb := μ.metricMeanDistance_toReal_le_add F hF μ t₀ t htt.le (hfin t)
  change a < m t
  linarith

end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}

/-- Journal Remark 4.8, one-sequence criterion for continuity: for a concentrated flow,
time continuity needs one strict sequence from each side that accumulates at `t₀`, for each
admissible conjugate heat flow. -/
theorem isTimeContinuousAt_iff_forall_sequences
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I) :
    F.IsTimeContinuousAt t₀ ↔
      ∀ (J : Set ℝ) (hJI : J ⊆ I) (h₀ : (t₀ : ℝ) ∈ J)
        (μ : (F.restrict hJI).ConjugateHeatFlow),
        (∀ t, metricVariance
          (μ.probability t : Measure ((F.restrict hJI).Slice t)) (μ.probability t) ≠ ∞) →
        HasLeftConvergentSequence (fun t : J => (metricMeanDistance
            (μ.probability t : Measure ((F.restrict hJI).Slice t)) (μ.probability t)).toReal)
          ⟨t₀, h₀⟩ (metricMeanDistance (μ.probability ⟨t₀, h₀⟩ :
            Measure ((F.restrict hJI).Slice ⟨t₀, h₀⟩)) (μ.probability ⟨t₀, h₀⟩)).toReal ∧
        HasRightConvergentSequence (fun t : J => (metricMeanDistance
            (μ.probability t : Measure ((F.restrict hJI).Slice t)) (μ.probability t)).toReal)
          ⟨t₀, h₀⟩ (metricMeanDistance (μ.probability ⟨t₀, h₀⟩ :
            Measure ((F.restrict hJI).Slice ⟨t₀, h₀⟩)) (μ.probability ⟨t₀, h₀⟩)).toReal := by
  constructor
  · intro hc J hJI h₀ μ hfin
    have h := hc J hJI h₀ μ hfin
    rw [continuousAt_iff_tendsto_sides_subtype_real] at h
    exact ⟨h.1.hasLeftConvergentSequence, h.2.hasRightConvergentSequence⟩
  · intro hs J hJI h₀ μ hfin
    obtain ⟨hl, hr⟩ := hs J hJI h₀ μ hfin
    rw [continuousAt_iff_tendsto_sides_subtype_real]
    exact ⟨(μ.tendsto_left_mean_iff_hasLeftConvergentSequence (F.restrict hJI)
        (hF.restrict F hJI) ⟨t₀, h₀⟩ hfin).mpr hl,
      (μ.tendsto_right_mean_iff_hasRightConvergentSequence (F.restrict hJI)
        (hF.restrict F hJI) ⟨t₀, h₀⟩ hfin).mpr hr⟩

/-- Journal Remark 4.8, one-sequence criterion for past continuity: for a concentrated flow,
one strict left sequence per admissible conjugate heat flow suffices. -/
theorem isPastContinuousAt_iff_forall_hasLeftConvergentSequence
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I) :
    F.IsPastContinuousAt t₀ ↔
      ∀ (J : Set ℝ) (hJI : J ⊆ I) (h₀ : (t₀ : ℝ) ∈ J)
        (μ : (F.restrict hJI).ConjugateHeatFlow),
        (∀ t, metricVariance
          (μ.probability t : Measure ((F.restrict hJI).Slice t)) (μ.probability t) ≠ ∞) →
        HasLeftConvergentSequence (fun t : J => (metricMeanDistance
            (μ.probability t : Measure ((F.restrict hJI).Slice t)) (μ.probability t)).toReal)
          ⟨t₀, h₀⟩ (metricMeanDistance (μ.probability ⟨t₀, h₀⟩ :
            Measure ((F.restrict hJI).Slice ⟨t₀, h₀⟩)) (μ.probability ⟨t₀, h₀⟩)).toReal := by
  rw [isPastContinuousAt_iff_forall_continuousWithinAt]
  constructor
  · intro hc J hJI h₀ μ hfin
    exact ((continuousWithinAt_Iic_iff_tendsto_left _ _).mp
      (hc J hJI h₀ μ hfin)).hasLeftConvergentSequence
  · intro hs J hJI h₀ μ hfin
    exact (continuousWithinAt_Iic_iff_tendsto_left _ _).mpr
      ((μ.tendsto_left_mean_iff_hasLeftConvergentSequence (F.restrict hJI)
        (hF.restrict F hJI) ⟨t₀, h₀⟩ hfin).mpr (hs J hJI h₀ μ hfin))

/-- Journal Remark 4.8, one-sequence criterion for future continuity: for a concentrated
flow, one strict right sequence per admissible conjugate heat flow suffices. -/
theorem isFutureContinuousAt_iff_forall_hasRightConvergentSequence
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I) :
    F.IsFutureContinuousAt t₀ ↔
      ∀ (J : Set ℝ) (hJI : J ⊆ I) (h₀ : (t₀ : ℝ) ∈ J)
        (μ : (F.restrict hJI).ConjugateHeatFlow),
        (∀ t, metricVariance
          (μ.probability t : Measure ((F.restrict hJI).Slice t)) (μ.probability t) ≠ ∞) →
        HasRightConvergentSequence (fun t : J => (metricMeanDistance
            (μ.probability t : Measure ((F.restrict hJI).Slice t)) (μ.probability t)).toReal)
          ⟨t₀, h₀⟩ (metricMeanDistance (μ.probability ⟨t₀, h₀⟩ :
            Measure ((F.restrict hJI).Slice ⟨t₀, h₀⟩)) (μ.probability ⟨t₀, h₀⟩)).toReal := by
  rw [isFutureContinuousAt_iff_forall_continuousWithinAt]
  constructor
  · intro hc J hJI h₀ μ hfin
    exact ((continuousWithinAt_Ici_iff_tendsto_right _ _).mp
      (hc J hJI h₀ μ hfin)).hasRightConvergentSequence
  · intro hs J hJI h₀ μ hfin
    exact (continuousWithinAt_Ici_iff_tendsto_right _ _).mpr
      ((μ.tendsto_right_mean_iff_hasRightConvergentSequence (F.restrict hJI)
        (hF.restrict F hJI) ⟨t₀, h₀⟩ hfin).mpr (hs J hJI h₀ μ hfin))

/-- Journal Remark 4.8, semicontinuity reading for the past: for a concentrated flow, past
continuity is lower semicontinuity from the left of every admissible mean distance. -/
theorem isPastContinuousAt_iff_forall_eventually_left_lt
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I) :
    F.IsPastContinuousAt t₀ ↔
      ∀ (J : Set ℝ) (hJI : J ⊆ I) (h₀ : (t₀ : ℝ) ∈ J)
        (μ : (F.restrict hJI).ConjugateHeatFlow),
        (∀ t, metricVariance
          (μ.probability t : Measure ((F.restrict hJI).Slice t)) (μ.probability t) ≠ ∞) →
        ∀ a < (metricMeanDistance (μ.probability ⟨t₀, h₀⟩ :
            Measure ((F.restrict hJI).Slice ⟨t₀, h₀⟩)) (μ.probability ⟨t₀, h₀⟩)).toReal,
          ∀ᶠ t in comap (fun t : J => (t : ℝ)) (𝓝[<] (t₀ : ℝ)),
            a < (metricMeanDistance (μ.probability t :
              Measure ((F.restrict hJI).Slice t)) (μ.probability t)).toReal := by
  rw [isPastContinuousAt_iff_forall_continuousWithinAt]
  constructor
  · intro hc J hJI h₀ μ hfin
    exact (μ.tendsto_left_mean_iff_eventually_lt (F.restrict hJI) (hF.restrict F hJI)
      ⟨t₀, h₀⟩ hfin).mp ((continuousWithinAt_Iic_iff_tendsto_left _ _).mp
        (hc J hJI h₀ μ hfin))
  · intro hs J hJI h₀ μ hfin
    exact (continuousWithinAt_Iic_iff_tendsto_left _ _).mpr
      ((μ.tendsto_left_mean_iff_eventually_lt (F.restrict hJI)
        (hF.restrict F hJI) ⟨t₀, h₀⟩ hfin).mpr (hs J hJI h₀ μ hfin))

/-- Journal Remark 4.8, semicontinuity reading for the future: for a concentrated flow,
future continuity is upper semicontinuity from the right of every admissible mean
distance. -/
theorem isFutureContinuousAt_iff_forall_eventually_right_lt
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I) :
    F.IsFutureContinuousAt t₀ ↔
      ∀ (J : Set ℝ) (hJI : J ⊆ I) (h₀ : (t₀ : ℝ) ∈ J)
        (μ : (F.restrict hJI).ConjugateHeatFlow),
        (∀ t, metricVariance
          (μ.probability t : Measure ((F.restrict hJI).Slice t)) (μ.probability t) ≠ ∞) →
        ∀ b > (metricMeanDistance (μ.probability ⟨t₀, h₀⟩ :
            Measure ((F.restrict hJI).Slice ⟨t₀, h₀⟩)) (μ.probability ⟨t₀, h₀⟩)).toReal,
          ∀ᶠ t in comap (fun t : J => (t : ℝ)) (𝓝[>] (t₀ : ℝ)),
            (metricMeanDistance (μ.probability t :
              Measure ((F.restrict hJI).Slice t)) (μ.probability t)).toReal < b := by
  rw [isFutureContinuousAt_iff_forall_continuousWithinAt]
  constructor
  · intro hc J hJI h₀ μ hfin
    exact (μ.tendsto_right_mean_iff_eventually_lt (F.restrict hJI) (hF.restrict F hJI)
      ⟨t₀, h₀⟩ hfin).mp ((continuousWithinAt_Ici_iff_tendsto_right _ _).mp
        (hc J hJI h₀ μ hfin))
  · intro hs J hJI h₀ μ hfin
    exact (continuousWithinAt_Ici_iff_tendsto_right _ _).mpr
      ((μ.tendsto_right_mean_iff_eventually_lt (F.restrict hJI)
        (hF.restrict F hJI) ⟨t₀, h₀⟩ hfin).mpr (hs J hJI h₀ μ hfin))

end Bamler.MetricFlow
