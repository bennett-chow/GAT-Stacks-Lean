/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatFlow
import RicciFlow.MeasureTheory.MetricMeanDistance.Basic
/-! # Time continuity of metric flows
The source quantifies over all time subsets and all conjugate heat flows with finite variance.
No concentration or support assumption is included in this definition.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}

/-- Journal Definition 4.7: every finite-variance conjugate heat flow on every time
subset containing the reference time has continuous independent mean distance there. -/
def IsTimeContinuousAt (F : MetricFlow I) (t₀ : I) : Prop :=
  ∀ (J : Set ℝ) (hJI : J ⊆ I) (h₀ : (t₀ : ℝ) ∈ J)
    (μ : (F.restrict hJI).ConjugateHeatFlow),
    (∀ t : J, metricVariance (μ.probability t : Measure ((F.restrict hJI).Slice t))
      (μ.probability t) ≠ ∞) →
    ContinuousAt (fun t : J => (metricMeanDistance
      (μ.probability t : Measure ((F.restrict hJI).Slice t)) (μ.probability t)).toReal)
      ⟨t₀, h₀⟩
/-- Continuity after restricting to the closed past of the reference time. -/
def IsPastContinuousAt (F : MetricFlow I) (t₀ : I) : Prop :=
  (F.restrict (show I ∩ Iic (t₀ : ℝ) ⊆ I from inter_subset_left)).IsTimeContinuousAt
    ⟨t₀, t₀.property, (show (t₀ : ℝ) ≤ t₀ from le_rfl)⟩
/-- Continuity after restricting to the closed future of the reference time. -/
def IsFutureContinuousAt (F : MetricFlow I) (t₀ : I) : Prop :=
  (F.restrict (show I ∩ Ici (t₀ : ℝ) ⊆ I from inter_subset_left)).IsTimeContinuousAt
    ⟨t₀, t₀.property, (show (t₀ : ℝ) ≤ t₀ from le_rfl)⟩
/-- Time continuity at every time in the domain. -/
def IsTimeContinuous (F : MetricFlow I) : Prop := ∀ t₀, F.IsTimeContinuousAt t₀
/-- Past continuity at every time in the domain. -/
def IsPastContinuous (F : MetricFlow I) : Prop := ∀ t₀, F.IsPastContinuousAt t₀
/-- Future continuity at every time in the domain. -/
def IsFutureContinuous (F : MetricFlow I) : Prop := ∀ t₀, F.IsFutureContinuousAt t₀
/-- Time continuity survives an arbitrary restriction of the time domain. -/
theorem IsTimeContinuousAt.restrict (F : MetricFlow I) {J : Set ℝ} (hJI : J ⊆ I)
    (t₀ : J) (h : F.IsTimeContinuousAt ⟨t₀, hJI t₀.property⟩) :
    (F.restrict hJI).IsTimeContinuousAt t₀ := by
  intro K hKJ h₀ μ hfin
  exact h K (hKJ.trans hJI) h₀ μ hfin
/-- Time continuity implies past continuity. -/
theorem IsTimeContinuousAt.past (F : MetricFlow I) (t₀ : I)
    (h : F.IsTimeContinuousAt t₀) : F.IsPastContinuousAt t₀ :=
  h.restrict F (show I ∩ Iic (t₀ : ℝ) ⊆ I from inter_subset_left)
    ⟨t₀, t₀.property, (show (t₀ : ℝ) ≤ t₀ from le_rfl)⟩
/-- Time continuity implies future continuity. -/
theorem IsTimeContinuousAt.future (F : MetricFlow I) (t₀ : I)
    (h : F.IsTimeContinuousAt t₀) : F.IsFutureContinuousAt t₀ :=
  h.restrict F (show I ∩ Ici (t₀ : ℝ) ⊆ I from inter_subset_left)
    ⟨t₀, t₀.property, (show (t₀ : ℝ) ≤ t₀ from le_rfl)⟩
/-- The two one-sided notions together are exactly time continuity, on arbitrary time sets. -/
theorem isTimeContinuousAt_iff_past_future (F : MetricFlow I) (t₀ : I) :
    F.IsTimeContinuousAt t₀ ↔ F.IsPastContinuousAt t₀ ∧ F.IsFutureContinuousAt t₀ := by
  refine ⟨fun h => ⟨h.past F t₀, h.future F t₀⟩, ?_⟩
  rintro ⟨hleft, hright⟩ J hJI h₀ μ hfin
  let JL := J ∩ Iic (t₀ : ℝ)
  let JR := J ∩ Ici (t₀ : ℝ)
  have hL : JL ⊆ I ∩ Iic (t₀ : ℝ) := fun x hx => ⟨hJI hx.1, hx.2⟩
  have hR : JR ⊆ I ∩ Ici (t₀ : ℝ) := fun x hx => ⟨hJI hx.1, hx.2⟩
  let μL : ((F.restrict inter_subset_left).restrict hL).ConjugateHeatFlow :=
    ⟨fun t => μ.probability ⟨t, t.property.1⟩,
      fun s t hst => μ.reproduction ⟨s, s.property.1⟩ ⟨t, t.property.1⟩ hst⟩
  let μR : ((F.restrict inter_subset_left).restrict hR).ConjugateHeatFlow :=
    ⟨fun t => μ.probability ⟨t, t.property.1⟩,
      fun s t hst => μ.reproduction ⟨s, s.property.1⟩ ⟨t, t.property.1⟩ hst⟩
  have hcL := hleft JL hL ⟨h₀, (show (t₀ : ℝ) ≤ t₀ from le_rfl)⟩ μL
    (fun t => hfin ⟨t, t.property.1⟩)
  have hcR := hright JR hR ⟨h₀, (show (t₀ : ℝ) ≤ t₀ from le_rfl)⟩ μR
    (fun t => hfin ⟨t, t.property.1⟩)
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δL, hδL, hgoodL⟩ := Metric.continuousAt_iff.mp hcL ε hε
  obtain ⟨δR, hδR, hgoodR⟩ := Metric.continuousAt_iff.mp hcR ε hε
  refine ⟨min δL δR, lt_min hδL hδR, ?_⟩
  intro t ht
  by_cases hle : (t : ℝ) ≤ t₀
  · exact hgoodL (show dist (⟨t, t.property, hle⟩ : JL)
      ⟨t₀, h₀, (show (t₀ : ℝ) ≤ t₀ from le_rfl)⟩ < δL from
      ht.trans_le (min_le_left _ _))
  · exact hgoodR (show dist (⟨t, t.property, (not_le.mp hle).le⟩ : JR)
      ⟨t₀, h₀, (show (t₀ : ℝ) ≤ t₀ from le_rfl)⟩ < δR from ht.trans_le (min_le_right _ _))
/-- Global time continuity is equivalent to both global one-sided notions. -/
theorem isTimeContinuous_iff_past_future (F : MetricFlow.{u} I) :
    F.IsTimeContinuous ↔ F.IsPastContinuous ∧ F.IsFutureContinuous := by
  simp only [IsTimeContinuous, IsPastContinuous, IsFutureContinuous,
    isTimeContinuousAt_iff_past_future, forall_and]
/-- A time-continuous flow remains time-continuous on every time subset. -/
theorem IsTimeContinuous.restrict (F : MetricFlow.{u} I) {J : Set ℝ}
    (h : F.IsTimeContinuous) (hJI : J ⊆ I) : (F.restrict hJI).IsTimeContinuous := by
  intro t₀
  exact (h ⟨t₀, hJI t₀.property⟩).restrict F hJI t₀
/-- Flows with at most one point in each slice are time-continuous. -/
theorem isTimeContinuous_of_subsingleton (F : MetricFlow.{u} I)
    (hsub : ∀ t, Subsingleton (F.Slice t)) : F.IsTimeContinuous := by
  intro t₀ J hJI h₀ μ _
  have hz : (fun t : J => (metricMeanDistance
      (μ.probability t : Measure ((F.restrict hJI).Slice t))
      (μ.probability t)).toReal) = fun _ => 0 := by
    funext t
    have : Subsingleton ((F.restrict hJI).Slice t) := hsub ⟨t, hJI t.property⟩
    have he : ∀ x y : (F.restrict hJI).Slice t, edist x y = 0 := fun x y =>
      (edist_eq_zero.mpr (Subsingleton.elim x y))
    simp only [metricMeanDistance, he, lintegral_zero, ENNReal.toReal_zero]
  rw [hz]
  exact continuousAt_const
/-- The actual one-point model is time-continuous on every time domain. -/
theorem onePoint_isTimeContinuous (I : Set ℝ) : (onePoint I).IsTimeContinuous :=
  isTimeContinuous_of_subsingleton (onePoint I) (fun _ => (inferInstance : Subsingleton PUnit.{1}))

end Bamler.MetricFlow
