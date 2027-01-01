/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.Measure.Coupling
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Reweighting a coupling along a dominated second marginal

If a probability measure `ν'` is dominated by `a • ν`, its Radon-Nikodym density
with respect to `ν` is at most `a` almost everywhere. Multiplying a coupling with
second marginal `ν` by that density, truncated at `a` and read on the second
coordinate, gives a probability measure with second marginal `ν'`, on which every
nonnegative measurable cost is at most `a` times its value on the coupling.
-/

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

/-- Reweighting a coupling by a bounded density of a dominated second marginal: the new
measure has the dominated second marginal and every nonnegative measurable cost grows by at
most the domination constant. -/
theorem IsCoupling.exists_reweight_snd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {q : Measure (X × Y)} {μ : Measure X} {ν ν' : Measure Y}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (hq : q.IsCoupling μ ν) {a : ℝ≥0∞} (hle : ν' ≤ a • ν) :
    ∃ q' : Measure (X × Y), IsProbabilityMeasure q' ∧ q'.snd = ν' ∧
      ∀ f : X × Y → ℝ≥0∞, Measurable f → ∫⁻ p, f p ∂q' ≤ a * ∫⁻ p, f p ∂q := by
  have hac : ν' ≪ ν := absolutelyContinuous_of_le_smul hle
  have hh : Measurable (ν'.rnDeriv ν) := measurable_rnDeriv ν' ν
  have hha : ν'.rnDeriv ν ≤ᵐ[ν] fun _ => a := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hh fun s _ _ => ?_
    rw [setLIntegral_rnDeriv hac s, setLIntegral_const, ← smul_eq_mul, ← smul_apply]
    exact hle s
  let g : Y → ℝ≥0∞ := fun y => min (ν'.rnDeriv ν y) a
  have hg : Measurable g := hh.min measurable_const
  have hgν : ν.withDensity g = ν' := by
    rw [withDensity_congr_ae (hha.mono fun y hy => min_eq_left hy),
      withDensity_rnDeriv_eq ν' ν hac]
  have hg2 : Measurable fun p : X × Y => g p.2 := hg.comp measurable_snd
  have hsnd : (q.withDensity fun p => g p.2).snd = ν' := by
    ext s hs
    rw [snd_apply hs, withDensity_apply _ (measurable_snd hs), ← hgν, withDensity_apply _ hs,
      ← hq.snd_eq, Measure.snd, setLIntegral_map hs hg measurable_snd]
  refine ⟨q.withDensity fun p => g p.2, ⟨by rw [← snd_univ, hsnd, measure_univ]⟩, hsnd,
    fun f hf => ?_⟩
  rw [lintegral_withDensity_eq_lintegral_mul q hg2 hf, ← lintegral_const_mul a hf]
  exact lintegral_mono fun p => mul_le_mul_left (min_le_right _ _) _

/-- The reweighted measure is a coupling of its own first marginal with the dominated
second marginal, and that first marginal is a probability measure. -/
theorem IsCoupling.exists_reweight_snd_isCoupling {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {q : Measure (X × Y)} {μ : Measure X} {ν ν' : Measure Y}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (hq : q.IsCoupling μ ν) {a : ℝ≥0∞} (hle : ν' ≤ a • ν) :
    ∃ q' : Measure (X × Y), q'.IsCoupling q'.fst ν' ∧ IsProbabilityMeasure q'.fst ∧
      ∀ f : X × Y → ℝ≥0∞, Measurable f → ∫⁻ p, f p ∂q' ≤ a * ∫⁻ p, f p ∂q := by
  obtain ⟨q', _, hsnd, hcost⟩ := hq.exists_reweight_snd hle
  exact ⟨q', ⟨rfl, hsnd⟩, inferInstance, hcost⟩

end MeasureTheory.Measure
