/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Weighted pushforwards and retained mass

The measure is always the explicit pushforward of a weighted original measure.
For a trajectory map, a final survival weight therefore reweights whole paths.
The target may be any measurable path space, including a bundled continuous path
space; no function-space measurability or path regularity is silently inferred.

This module does not produce the weights from a continuity equation.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory
variable {A P Z : Type*} [MeasurableSpace A] [MeasurableSpace P] [MeasurableSpace Z]
    {μ : Measure A} {γ : A → P} {wFinal wNow : A → ℝ≥0∞}

/-- A smaller final weight gives dominated pushforwards after any measurable
observation, such as evaluation of a full trajectory at an earlier time. -/
theorem map_map_withDensity_le
    (hγ : Measurable γ) {e : P → Z} (he : Measurable e) {ν : Measure Z}
    (hw : wFinal ≤ᵐ[μ] wNow)
    (hdom : Measure.map (e ∘ γ) (μ.withDensity wNow) ≤ ν) :
    Measure.map e
      (Measure.map γ (μ.withDensity wFinal)) ≤ ν := by
  rw [Measure.map_map he hγ]
  exact (Measure.map_mono (withDensity_mono hw)
    (he.comp hγ)).trans hdom

/-- A weight at most one defines a submeasure of the unweighted pushforward. -/
theorem map_withDensity_le_map_of_le_one
    (hγ : Measurable γ) (hw : wFinal ≤ᵐ[μ] 1) :
    Measure.map γ (μ.withDensity wFinal) ≤ Measure.map γ μ := by
  have hμ : μ.withDensity wFinal ≤ μ := by
    simpa using withDensity_mono hw
  exact Measure.map_mono hμ hγ

/-- The real-valued total mass of a nonnegative weighted pushforward.
No finiteness is asserted here; finiteness is supplied by the bounded-weight lemma. -/
theorem map_withDensity_real_univ_eq_integral
    (hγ : Measurable γ) {w : A → ℝ}
    (hw : AEStronglyMeasurable w μ) (hn : 0 ≤ᵐ[μ] w) :
    (Measure.map γ (μ.withDensity (fun a => ENNReal.ofReal (w a)))).real Set.univ =
      ∫ a, w a ∂μ := by
  rw [Measure.real_def, Measure.map_apply hγ MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (integral_eq_lintegral_of_nonneg_ae hn hw).symm
end MeasureTheory

namespace MeasureTheory
/-- A probability measure reweighted by a function in `[0,1]` has finite mass
between one minus the integrated loss bound and one. -/
theorem map_withDensity_real_univ_bounds
    {A P : Type*} [MeasurableSpace A] [MeasurableSpace P]
    {μ : Measure A} [IsProbabilityMeasure μ] {γ : A → P} {w : A → ℝ} {ε : ℝ}
    (hγ : Measurable γ) (hw : AEStronglyMeasurable w μ)
    (hn : 0 ≤ᵐ[μ] w) (h1 : w ≤ᵐ[μ] 1)
    (hloss : (∫ a, 1 - w a ∂μ) ≤ ε) :
    let plan := Measure.map γ (μ.withDensity (fun a => ENNReal.ofReal (w a)))
    IsFiniteMeasure plan ∧ 1 - ε ≤ plan.real Set.univ ∧ plan.real Set.univ ≤ 1 := by
  dsimp
  have hwd : (fun a => ENNReal.ofReal (w a)) ≤ᵐ[μ] 1 := by
    filter_upwards [h1] with a ha
    exact ENNReal.ofReal_le_one.mpr ha
  have hfin := isFiniteMeasure_of_le (Measure.map γ μ)
    (map_withDensity_le_map_of_le_one hγ hwd)
  have hi : Integrable w μ := (integrable_const (1 : ℝ)).mono' hw (by
    filter_upwards [hn, h1] with a hna h1a
    simpa only [Real.norm_eq_abs, abs_of_nonneg hna, Pi.one_apply] using h1a)
  have hmass := map_withDensity_real_univ_eq_integral hγ hw hn
  have hsub : (∫ a, 1 - w a ∂μ) = 1 - ∫ a, w a ∂μ := by
    rw [integral_sub (integrable_const (1 : ℝ)) hi]
    simp
  have hupper := integral_mono_ae hi (integrable_const (1 : ℝ)) h1
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hupper
  exact ⟨hfin, by linarith, by linarith⟩

/-- Integrated loss strictly below one gives strictly positive surviving mass. -/
theorem map_withDensity_real_univ_pos
    {A P : Type*} [MeasurableSpace A] [MeasurableSpace P]
    {μ : Measure A} [IsProbabilityMeasure μ] {γ : A → P} {w : A → ℝ} {ε : ℝ}
    (hγ : Measurable γ) (hw : AEStronglyMeasurable w μ)
    (hn : 0 ≤ᵐ[μ] w) (h1 : w ≤ᵐ[μ] 1)
    (hloss : (∫ a, 1 - w a ∂μ) ≤ ε) (hε : ε < 1) :
    0 < (Measure.map γ (μ.withDensity (fun a => ENNReal.ofReal (w a)))).real Set.univ := by
  exact lt_of_lt_of_le (sub_pos.mpr hε)
    (map_withDensity_real_univ_bounds hγ hw hn h1 hloss).2.1
end MeasureTheory

namespace MeasureTheory
/-- A density pulled back through a measurable map can be applied after pushforward. -/
theorem map_withDensity_comp_eq
    {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]
    {μ : Measure A} {φ : A → Z} {ρ : Z → ℝ≥0∞}
    (hφ : Measurable φ) (hρ : Measurable ρ) :
    Measure.map φ (μ.withDensity (ρ ∘ φ)) = (Measure.map φ μ).withDensity ρ := by
  ext s hs
  rw [Measure.map_apply hφ hs, withDensity_apply _ (hs.preimage hφ),
    withDensity_apply _ hs, setLIntegral_map hs hρ hφ]
  rfl

/-- A genuine Jacobian change-of-variables identity transfers a Lagrangian
pointwise density bound to domination of Eulerian measures. -/
theorem map_withDensity_le_of_jacobian
    {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]
    {μ : Measure A} {ν : Measure Z} {φ : A → Z}
    {j f : A → ℝ≥0∞} {ρ : Z → ℝ≥0∞}
    (hφ : Measurable φ) (hj : Measurable j) (hρ : Measurable ρ)
    (hJac : Measure.map φ (μ.withDensity j) = ν)
    (hf : f ≤ᵐ[μ] j * (ρ ∘ φ)) :
    Measure.map φ (μ.withDensity f) ≤ ν.withDensity ρ := by
  calc
    Measure.map φ (μ.withDensity f) ≤
        Measure.map φ (μ.withDensity (j * (ρ ∘ φ))) :=
      Measure.map_mono (withDensity_mono hf) hφ
    _ = ν.withDensity ρ := by
      rw [withDensity_mul μ hj (hρ.comp hφ), map_withDensity_comp_eq hφ hρ, hJac]
end MeasureTheory

