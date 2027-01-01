/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
/-! # Removing compact target restrictions without integrability assumptions -/
open Set MeasureTheory
open scoped ENNReal
namespace MeasureTheory
universe u v

/-- For a finite source measure and a measurable map into a complete second
countable metric target, a uniform bound on all compact-target restrictions
bounds the full nonnegative integral. The integrand need not be integrable or
finite-valued. Bounded truncation and compact inner regularity prove the claim. -/
theorem lintegral_le_of_compact_target_bounds
    {X : Type u} [MeasurableSpace X]
    {Z : Type v} [MetricSpace Z] [CompleteSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure X) [IsFiniteMeasure μ] (p : X → Z) (hp : Measurable p)
    (f : X → ℝ≥0∞) (hf : Measurable f) (B : ℝ≥0∞)
    (hB : ∀ K : Set Z, IsCompact K → (∫⁻ x, (p ⁻¹' K).indicator f x ∂μ) ≤ B) :
    (∫⁻ x, f x ∂μ) ≤ B := by
  have hn (n : ℕ) : (∫⁻ x, min (f x) (n : ℝ≥0∞) ∂μ) ≤ B := by
    let fn (x : X) : ℝ≥0∞ := min (f x) (n : ℝ≥0∞)
    have hfinite : (∫⁻ x, fn x ∂μ) ≠ ∞ := by
      apply ne_top_of_le_ne_top
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (measure_ne_top μ univ))
      exact (lintegral_mono fun x => min_le_right (f x) (n : ℝ≥0∞)).trans_eq (lintegral_const _)
    let : IsFiniteMeasure (μ.withDensity fn) := isFiniteMeasure_withDensity hfinite
    let τ : Measure Z := (μ.withDensity fn).map p
    have hτ : τ univ = ∫⁻ x, fn x ∂μ := by
      rw [show τ = (μ.withDensity fn).map p from rfl, Measure.map_apply hp MeasurableSet.univ,
        preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← hτ, MeasurableSet.univ.measure_eq_iSup_isCompact τ]
    refine iSup_le fun K => iSup_le fun _ => iSup_le fun hK => ?_
    calc
      τ K = ∫⁻ x in p ⁻¹' K, fn x ∂μ := by
        rw [show τ = (μ.withDensity fn).map p from rfl,
          Measure.map_apply hp hK.measurableSet, withDensity_apply _ (hp hK.measurableSet)]
      _ ≤ ∫⁻ x in p ⁻¹' K, f x ∂μ := lintegral_mono fun x => min_le_left _ _
      _ = ∫⁻ x, (p ⁻¹' K).indicator f x ∂μ := (lintegral_indicator (hp hK.measurableSet) f).symm
      _ ≤ B := hB K hK
  have he (x : X) : (⨆ n : ℕ, min (f x) (n : ℝ≥0∞)) = f x := by
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  calc
    _ = ∫⁻ x, ⨆ n : ℕ, min (f x) (n : ℝ≥0∞) ∂μ := by simp only [he]
    _ = ⨆ n : ℕ, ∫⁻ x, min (f x) (n : ℝ≥0∞) ∂μ :=
      lintegral_iSup (fun n => hf.min measurable_const)
        (fun n m hnm x => min_le_min_left _ (by exact_mod_cast hnm))
    _ ≤ B := iSup_le hn
end MeasureTheory
