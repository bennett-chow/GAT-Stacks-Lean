/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.TimeContinuityResidualAmbient
import RicciFlow.Bamler.MetricFlow.TimeContinuitySequenceDomain
import RicciFlow.Bamler.MetricFlow.FutureTimeContinuityAmbient
/-! # The past version of Theorem 4.9
Journal Theorem 4.9, the sentence after clause (f): the equivalences for past continuity
follow by applying the theorem to the restricted flow `𝒳_{≤ t₀}`, and the assumption
`supp 𝒳_{t₀} = 𝒳_{t₀}` may be dropped. Here `t₀` is the greatest time of `𝒳_{≤ t₀}`, so
its intrinsic support is the whole slice.

Packaged clauses: (a)⇔(c) and (a)⇔(e) with no extra hypothesis, (a)⇔(b) and (a)⇔(d) with a
point at time `t₀`, and (f)⇒(a). The (d) clause has only the left sequence, because the
right side of `𝒳_{≤ t₀}` is empty.

A point at time `t₀` is needed for (a)⇒(b),(d). At time one, `extinctFlow` has an empty
slice. It is past continuous there, but no conjugate heat flow contains that time, so there
is no witness.

The future (a)⇔(e) clause is also proved without local nonemptiness, and the future
(a)⇔(c) clause is packaged.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
  Bamler
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}

/-- Journal Theorem 4.9(a)⇔(c), past version. No support or nonemptiness hypothesis is
needed, because both clauses are universal. -/
theorem isPastContinuousAt_iff_tendsto_gromovWassersteinOne
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I) :
    F.IsPastContinuousAt t₀ ↔
      let P := I ∩ Iic (t₀ : ℝ)
      let G := F.restrict (show P ⊆ I from inter_subset_left)
      ∀ (J : Set ℝ) (hJP : J ⊆ P) (h₀ : (t₀ : ℝ) ∈ J)
        (μ : (G.restrict hJP).ConjugateHeatFlow),
        (∀ t, metricVariance
          (μ.probability t : Measure ((G.restrict hJP).Slice t)) (μ.probability t) ≠ ∞) →
        Tendsto (fun t => gromovWassersteinOne (μ.probability t) (μ.probability ⟨t₀, h₀⟩))
          (𝓝 ⟨t₀, h₀⟩) (𝓝 0) := by
  let P := I ∩ Iic (t₀ : ℝ)
  have hPI : P ⊆ I := inter_subset_left
  let G := F.restrict hPI
  let T : P := ⟨t₀, t₀.property, (show (t₀ : ℝ) ≤ t₀ from le_rfl)⟩
  change G.IsTimeContinuousAt T ↔ _
  exact G.isTimeContinuousAt_iff_tendsto_gromovWassersteinOne (hF.restrict F hPI) T

/-- Journal Theorem 4.9(a)⇔(b), past version. The support assumption is dropped. A point at
time `t₀` is assumed, which is needed to produce a witness. -/
theorem isPastContinuousAt_iff_exists_local_fullSupport_conjugateHeatFlow
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I)
    (hne : Nonempty (F.Slice t₀)) :
    F.IsPastContinuousAt t₀ ↔
      let P := I ∩ Iic (t₀ : ℝ)
      let G := F.restrict (show P ⊆ I from inter_subset_left)
      ∃ (J : Set ℝ) (hJP : J ⊆ P) (h₀ : (t₀ : ℝ) ∈ J),
        (∃ ε : ℝ, 0 < ε ∧ P ∩ Ioo ((t₀ : ℝ) - ε) ((t₀ : ℝ) + ε) ⊆ J) ∧
        ∃ ν : (G.restrict hJP).ConjugateHeatFlow,
          (∀ t, metricVariance
            (ν.probability t : Measure ((G.restrict hJP).Slice t)) (ν.probability t) ≠ ∞) ∧
          (ν.probability ⟨t₀, h₀⟩ :
            Measure ((G.restrict hJP).Slice ⟨t₀, h₀⟩)).support = univ ∧
          ContinuousAt (fun t => (metricMeanDistance
            (ν.probability t : Measure ((G.restrict hJP).Slice t))
            (ν.probability t)).toReal) ⟨t₀, h₀⟩ := by
  let P := I ∩ Iic (t₀ : ℝ)
  have hPI : P ⊆ I := inter_subset_left
  let G := F.restrict hPI
  let T : P := ⟨t₀, t₀.property, (show (t₀ : ℝ) ≤ t₀ from le_rfl)⟩
  change G.IsTimeContinuousAt T ↔ _
  exact G.isTimeContinuousAt_iff_exists_local_fullSupport_conjugateHeatFlow
    (hF.restrict F hPI) T (G.sliceSupport_eq_univ_of_greatest T (fun t => t.property.2))
    one_pos (fun t _ => F.nonempty_slice_of_le
      (show (⟨t, t.property.1⟩ : I) ≤ t₀ from t.property.2) hne)

/-- Journal Theorem 4.9(a)⇔(d), past version, with one strictly increasing sequence. The
support assumption is dropped. A point at time `t₀` is assumed. -/
theorem isPastContinuousAt_iff_exists_local_fullSupport_monotone_sequence
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I)
    (hne : Nonempty (F.Slice t₀)) :
    F.IsPastContinuousAt t₀ ↔
      let P := I ∩ Iic (t₀ : ℝ)
      let G := F.restrict (show P ⊆ I from inter_subset_left)
      ∃ (J : Set ℝ) (hJP : J ⊆ P) (h₀ : (t₀ : ℝ) ∈ J),
        (∃ ε : ℝ, 0 < ε ∧ P ∩ Ioo ((t₀ : ℝ) - ε) ((t₀ : ℝ) + ε) ⊆ J) ∧
        ∃ ν : (G.restrict hJP).ConjugateHeatFlow,
          (∀ t, metricVariance
            (ν.probability t : Measure ((G.restrict hJP).Slice t)) (ν.probability t) ≠ ∞) ∧
          (ν.probability ⟨t₀, h₀⟩ :
            Measure ((G.restrict hJP).Slice ⟨t₀, h₀⟩)).support = univ ∧
          ((∀ s : J, (t₀ : ℝ) ≤ s) ∨
            ∃ u : ℕ → J, StrictMono u ∧ (∀ n, (u n : ℝ) < t₀) ∧
              Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (t₀ : ℝ)) ∧
              Tendsto (fun n => gromovWassersteinOne
                (ν.probability (u n)) (ν.probability ⟨t₀, h₀⟩)) atTop (𝓝 0)) := by
  let P := I ∩ Iic (t₀ : ℝ)
  have hPI : P ⊆ I := inter_subset_left
  let G := F.restrict hPI
  let T : P := ⟨t₀, t₀.property, (show (t₀ : ℝ) ≤ t₀ from le_rfl)⟩
  change G.IsTimeContinuousAt T ↔ _
  rw [G.isTimeContinuousAt_iff_exists_local_fullSupport_monotone_sequences
    (hF.restrict F hPI) T (G.sliceSupport_eq_univ_of_greatest T (fun t => t.property.2))
    one_pos (fun t _ => F.nonempty_slice_of_le
      (show (⟨t, t.property.1⟩ : I) ≤ t₀ from t.property.2) hne)]
  constructor
  · rintro ⟨J, hJP, h₀, hnear, ν, hfin, hs, hL, _⟩
    exact ⟨J, hJP, h₀, hnear, ν, hfin, hs, hL⟩
  · rintro ⟨J, hJP, h₀, hnear, ν, hfin, hs, hL⟩
    exact ⟨J, hJP, h₀, hnear, ν, hfin, hs, hL, Or.inl fun s => (hJP s.property).2⟩

/-- Journal Theorem 4.9(a)⇔(e), past version, with no hypothesis beyond concentration. -/
theorem isPastContinuousAt_iff_hasSimultaneousAmbientAt
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I) :
    F.IsPastContinuousAt t₀ ↔
      (F.restrict (show I ∩ Iic (t₀ : ℝ) ⊆ I from inter_subset_left)).HasSimultaneousAmbientAt
        ⟨t₀, t₀.property, (show (t₀ : ℝ) ≤ t₀ from le_rfl)⟩ := by
  let P := I ∩ Iic (t₀ : ℝ)
  have hPI : P ⊆ I := inter_subset_left
  let G := F.restrict hPI
  let T : P := ⟨t₀, t₀.property, (show (t₀ : ℝ) ≤ t₀ from le_rfl)⟩
  change G.IsTimeContinuousAt T ↔ _
  exact G.isTimeContinuousAt_iff_hasSimultaneousAmbientAt_of_fullSupport (hF.restrict F hPI) T
    (G.sliceSupport_eq_univ_of_greatest T (fun t => t.property.2))

/-- Journal Theorem 4.9(f)⇒(a), past version: variance continuity of one local full-support
witness on `𝒳_{≤ t₀}` implies past continuity. -/
theorem isPastContinuousAt_of_local_fullSupport_variance_continuous
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I)
    {J : Set ℝ} (hJP : J ⊆ I ∩ Iic (t₀ : ℝ)) (h₀ : (t₀ : ℝ) ∈ J)
    {ε : ℝ} (hε : 0 < ε)
    (hnear : I ∩ Iic (t₀ : ℝ) ∩ Ioo ((t₀ : ℝ) - ε) ((t₀ : ℝ) + ε) ⊆ J)
    (ν : ((F.restrict (show I ∩ Iic (t₀ : ℝ) ⊆ I from inter_subset_left)).restrict
      hJP).ConjugateHeatFlow)
    (hfin : ∀ t : J, metricVariance (ν.probability t : Measure
      (((F.restrict (show I ∩ Iic (t₀ : ℝ) ⊆ I from inter_subset_left)).restrict hJP).Slice t))
      (ν.probability t) ≠ ∞)
    (hsupport : (ν.probability ⟨t₀, h₀⟩ : Measure
      (((F.restrict (show I ∩ Iic (t₀ : ℝ) ⊆ I from inter_subset_left)).restrict hJP).Slice
        ⟨t₀, h₀⟩)).support = univ)
    (hc : ContinuousAt (fun t : J => (metricVariance (ν.probability t : Measure
      (((F.restrict (show I ∩ Iic (t₀ : ℝ) ⊆ I from inter_subset_left)).restrict hJP).Slice t))
      (ν.probability t)).toReal) ⟨t₀, h₀⟩) :
    F.IsPastContinuousAt t₀ := by
  let P := I ∩ Iic (t₀ : ℝ)
  have hPI : P ⊆ I := inter_subset_left
  let G := F.restrict hPI
  let T : P := ⟨t₀, t₀.property, (show (t₀ : ℝ) ≤ t₀ from le_rfl)⟩
  change G.IsTimeContinuousAt T
  exact G.isTimeContinuousAt_of_local_fullSupport_variance_continuous (hF.restrict F hPI) T
    hJP h₀ hε hnear ν hfin hsupport hc

end Bamler.MetricFlow

namespace Bamler.MetricFlow

/-- Counterexample to the past clause (a)⇒(b) without a point at time `t₀`: at time one,
`extinctFlow` is past continuous, but no local full-support witness exists. -/
theorem extinctFlow_isPastContinuousAt_one_without_witness :
    extinctFlow.IsPastContinuousAt ⟨1, by simp⟩ ∧
    ¬ (let P := Ici (0 : ℝ) ∩ Iic 1
      let G := extinctFlow.restrict (show P ⊆ Ici 0 from inter_subset_left)
      ∃ (J : Set ℝ) (hJP : J ⊆ P) (h₀ : (1 : ℝ) ∈ J),
        (∃ ε : ℝ, 0 < ε ∧ P ∩ Ioo (1 - ε) (1 + ε) ⊆ J) ∧
        ∃ ν : (G.restrict hJP).ConjugateHeatFlow,
          (∀ t, metricVariance
            (ν.probability t : Measure ((G.restrict hJP).Slice t)) (ν.probability t) ≠ ∞) ∧
          (ν.probability ⟨1, h₀⟩ :
            Measure ((G.restrict hJP).Slice ⟨1, h₀⟩)).support = univ ∧
          ContinuousAt (fun t => (metricMeanDistance
            (ν.probability t : Measure ((G.restrict hJP).Slice t))
            (ν.probability t)).toReal) ⟨1, h₀⟩) := by
  refine ⟨(extinctFlow_isTimeContinuous _).past _ _, ?_⟩
  rintro ⟨J, hJP, h₀, -, ν, -⟩
  obtain ⟨⟨_, h⟩⟩ := (ν.probability ⟨1, h₀⟩).nonempty
  change (1 : ℝ) = 0 at h
  norm_num at h

end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}

/-- Journal Theorem 4.9(a)⇔(c), future version, with no support or nonemptiness
hypothesis. -/
theorem isFutureContinuousAt_iff_tendsto_gromovWassersteinOne
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I) :
    F.IsFutureContinuousAt t₀ ↔
      let P := I ∩ Ici (t₀ : ℝ)
      let G := F.restrict (show P ⊆ I from inter_subset_left)
      ∀ (J : Set ℝ) (hJP : J ⊆ P) (h₀ : (t₀ : ℝ) ∈ J)
        (μ : (G.restrict hJP).ConjugateHeatFlow),
        (∀ t, metricVariance
          (μ.probability t : Measure ((G.restrict hJP).Slice t)) (μ.probability t) ≠ ∞) →
        Tendsto (fun t => gromovWassersteinOne (μ.probability t) (μ.probability ⟨t₀, h₀⟩))
          (𝓝 ⟨t₀, h₀⟩) (𝓝 0) := by
  let P := I ∩ Ici (t₀ : ℝ)
  have hPI : P ⊆ I := inter_subset_left
  let G := F.restrict hPI
  let T : P := ⟨t₀, t₀.property, (show (t₀ : ℝ) ≤ t₀ from le_rfl)⟩
  change G.IsTimeContinuousAt T ↔ _
  exact G.isTimeContinuousAt_iff_tendsto_gromovWassersteinOne (hF.restrict F hPI) T

/-- At a least time, the simultaneous ambient criterion needs neither a support nor a
local-nonemptiness hypothesis. -/
theorem isTimeContinuousAt_iff_hasSimultaneousAmbientAt_of_forall_le
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (t₀ : I) (hleast : ∀ t : I, t₀ ≤ t) :
    F.IsTimeContinuousAt t₀ ↔ F.HasSimultaneousAmbientAt t₀ := by
  refine ⟨fun hc => ?_, HasSimultaneousAmbientAt.isTimeContinuousAt F t₀⟩
  by_cases hne : Nonempty (F.Slice t₀)
  · let K := F.nonemptyTimes
    have hKI : K ⊆ I := F.nonemptyTimes_subset
    have h₀K : (t₀ : ℝ) ∈ K := ⟨t₀.property, hne⟩
    apply HasSimultaneousAmbientAt.of_restrict F hKI t₀ h₀K (fun t ht => ⟨t.property, ht⟩)
    exact ((F.restrict hKI).isTimeContinuousAt_iff_hasSimultaneousAmbientAt_of_least
      (hF.restrict F hKI) ⟨t₀, h₀K⟩ (fun t => hleast ⟨t, hKI t.property⟩) one_pos
      (fun t _ => t.property.2)).mp (hc.restrict F hKI ⟨t₀, h₀K⟩)
  · exact F.hasSimultaneousAmbientAt_of_not_nonempty t₀ hne

/-- Journal Theorem 4.9(a)⇔(e), future version, with no support or nonemptiness
hypothesis. -/
theorem isFutureContinuousAt_iff_hasSimultaneousAmbientAt
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I) :
    F.IsFutureContinuousAt t₀ ↔
      (F.restrict (show I ∩ Ici (t₀ : ℝ) ⊆ I from inter_subset_left)).HasSimultaneousAmbientAt
        ⟨t₀, t₀.property, (show (t₀ : ℝ) ≤ t₀ from le_rfl)⟩ := by
  let P := I ∩ Ici (t₀ : ℝ)
  have hPI : P ⊆ I := inter_subset_left
  let G := F.restrict hPI
  let T : P := ⟨t₀, t₀.property, (show (t₀ : ℝ) ≤ t₀ from le_rfl)⟩
  change G.IsTimeContinuousAt T ↔ _
  exact G.isTimeContinuousAt_iff_hasSimultaneousAmbientAt_of_forall_le (hF.restrict F hPI) T
    (fun t => t.property.2)

end Bamler.MetricFlow
