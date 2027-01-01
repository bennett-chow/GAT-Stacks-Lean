/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted normalization of the chart averages on the resolution.
-/
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # A probability measure for a chart ball

The chart inverse need only be measurable for volume on the chosen
ball. For a fixed radius, translation invariance makes the domination
constant independent of the center. For an arbitrary neighborhood,
apply the result inside an open neighborhood contained in it.
-/

open Set Filter MeasureTheory Metric
open scoped ENNReal

namespace MMPCheck

/-- Normalize the image of restricted Haar volume and use this same
probability for all measurable tests bounded on the image of the ball. -/
theorem ball_probability {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
    (ρ : Measure E) [Measure.IsAddHaarMeasure ρ] (ν : Measure M) [IsFiniteMeasure ν]
    (y : E) {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (c : E → M) (hc : AEMeasurable c (ρ.restrict (ball y r)))
    {O : Set M} (hO : MeasurableSet O) (ho : MapsTo c (ball y r) O)
    (dom : (ρ.restrict (ball y r)).map c ≤ ENNReal.ofReal a • ν) :
    ∃ σ : Measure M, IsProbabilityMeasure σ ∧
      (∀ D : Set M, σ.real D ≤ (a / ρ.real (ball (0 : E) r)) * ν.real D) ∧
      (∀ᵐ z ∂σ, z ∈ O) ∧
      ∀ f : M → ℝ, Measurable f → (∃ C : ℝ, ∀ z ∈ ball y r, |f (c z)| ≤ C) →
        Integrable f σ ∧ (∫ z, f z ∂σ) = (∫ z in ball y r, f (c z) ∂ρ) / ρ.real (ball y r) := by
  let μ := (ρ.restrict (ball y r)).map c
  let σ := (ρ (ball y r))⁻¹ • μ
  have hp : IsProbabilityMeasure σ := by
    constructor
    unfold σ μ
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply_of_aemeasurable hc .univ,
      preimage_univ, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel (measure_ball_pos ρ y hr).ne' measure_ball_ne_top]
  have along (P : M → Prop) (hm : MeasurableSet {z | P z})
      (h : ∀ z ∈ ball y r, P (c z)) : ∀ᵐ z ∂σ, P z := by
    have good : ∀ᵐ z ∂μ, P z := by
      apply (ae_map_iff hc hm).mpr
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      exact h z hz
    exact Measure.ae_smul_measure good (ρ (ball y r))⁻¹
  refine ⟨σ, hp, ?_, along (fun z => z ∈ O) hO (fun _ hz => ho hz), ?_⟩
  · intro D
    have hμ : μ.real D ≤ a * ν.real D := by
      have h := dom D
      rw [Measure.smul_apply, smul_eq_mul] at h
      have fin : ENNReal.ofReal a * ν D ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν D)
      simpa only [μ, measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le]
        using ENNReal.toReal_mono fin h
    calc
      σ.real D = (ρ.real (ball y r))⁻¹ * μ.real D := by
        simp only [σ, measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
          ENNReal.toReal_inv]
      _ ≤ (ρ.real (ball y r))⁻¹ * (a * ν.real D) :=
        mul_le_mul_of_nonneg_left hμ (inv_nonneg.mpr measureReal_nonneg)
      _ = _ := by
        rw [Measure.addHaar_real_ball_center ρ y r, div_eq_mul_inv,
          mul_comm a (ρ.real (ball (0 : E) r))⁻¹, mul_assoc]
  intro f hf hb
  obtain ⟨C, hC⟩ := hb
  constructor
  · apply Integrable.of_bound hf.aestronglyMeasurable C
    apply along (fun z => ‖f z‖ ≤ C) (measurableSet_le hf.norm measurable_const)
    intro z hz
    rw [Real.norm_eq_abs]
    exact hC z hz
  unfold σ μ
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    integral_map hc hf.aestronglyMeasurable, measureReal_def, div_eq_mul_inv, mul_comm]

end MMPCheck
