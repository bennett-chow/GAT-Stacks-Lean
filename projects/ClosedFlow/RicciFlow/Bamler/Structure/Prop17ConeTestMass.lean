/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.UrysohnsLemma

/-! # Mass bounds from convergence against compactly supported tests

Generic measure theory used in the Section 17 reduction of Bamler III
(arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, around line 6011) and in
the project notes, paragraph
"The amount of link volume needed for the contradiction".

There the tests are transported compactly supported functions valued in `[0,1]`
and every row measure is a probability measure. If a sequence of measures with
total mass at most `c` converges to `μ` against all such tests, then `μ` has
total mass at most `c`. We also record that pulling a measure back along an
injective map with measurable images does not increase total mass.
-/

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped ENNReal

namespace RicciFlow.Bamler.Structure

/-- A limit, against compactly supported `[0,1]`-valued tests, of measures with total mass
at most `c` has total mass at most `c`. -/
theorem measure_univ_le_of_tendsto_compact_tests {U : Type*} [TopologicalSpace U]
    [T2Space U] [LocallyCompactSpace U] [MeasurableSpace U] [BorelSpace U]
    (μ : Measure U) [μ.Regular] [IsLocallyFiniteMeasure μ]
    (ν : ℕ → Measure U) (c : ℝ≥0∞) (hν : ∀ i, ν i Set.univ ≤ c)
    (hconv : ∀ h : CompactlySupportedContinuousMap U ℝ, 0 ≤ h → (∀ x, h x ≤ 1) →
      Tendsto (fun i => ∫ x, h x ∂ν i) atTop (nhds (∫ x, h x ∂μ))) :
    μ Set.univ ≤ c := by
  -- Every compact set has measure at most `c`.
  have hK : ∀ K : Set U, IsCompact K → μ K ≤ c := by
    intro K hKc
    rcases eq_or_ne c ∞ with rfl | hc
    · exact le_top
    obtain ⟨f, hf1, -, hfc, hf01⟩ :=
      exists_continuous_one_zero_of_isCompact hKc isClosed_empty (disjoint_empty K)
    let h : CompactlySupportedContinuousMap U ℝ := ⟨f, hfc⟩
    have hh0 : 0 ≤ h := fun x => (hf01 x).1
    have hh1 : ∀ x, h x ≤ 1 := fun x => (hf01 x).2
    have hlim := hconv h hh0 hh1
    -- Each row integral is at most `c.toReal`.
    have hrow : ∀ i, ∫ x, h x ∂ν i ≤ c.toReal := by
      intro i
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hh0)
        f.continuous.aestronglyMeasurable]
      refine ENNReal.toReal_mono hc ?_
      calc ∫⁻ x, ENNReal.ofReal (h x) ∂ν i ≤ ∫⁻ _, 1 ∂ν i := by
            refine lintegral_mono fun x => ?_
            exact ENNReal.ofReal_le_one.mpr (hh1 x)
        _ = ν i Set.univ := by simp
        _ ≤ c := hν i
    have hμh : ∫ x, h x ∂μ ≤ c.toReal := le_of_tendsto' hlim hrow
    have hint : Integrable h μ := f.continuous.integrable_of_hasCompactSupport hfc
    calc μ K = ∫⁻ x, K.indicator 1 x ∂μ :=
          (lintegral_indicator_one hKc.isClosed.measurableSet).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal (h x) ∂μ := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ K
          · have : h x = 1 := hf1 hx
            simp [hx, this]
          · simp [hx]
      _ = ENNReal.ofReal (∫ x, h x ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hh0)).symm
      _ ≤ ENNReal.ofReal c.toReal := ENNReal.ofReal_le_ofReal hμh
      _ = c := ENNReal.ofReal_toReal hc
  rw [isOpen_univ.measure_eq_iSup_isCompact μ]
  exact iSup₂_le fun K _ => iSup_le fun hKc => hK K hKc

/-- Pulling a measure back along an injective map with measurable images does not increase
its total mass. -/
theorem comap_univ_le_of_injective {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    {ψ : U → X} (hψ : Function.Injective ψ)
    (hmeas : ∀ s, MeasurableSet s → MeasurableSet (ψ '' s)) (ν : Measure X) :
    (ν.comap ψ) Set.univ ≤ ν Set.univ := by
  rw [Measure.comap_apply ψ hψ hmeas ν MeasurableSet.univ]
  exact measure_mono (subset_univ _)

end RicciFlow.Bamler.Structure
