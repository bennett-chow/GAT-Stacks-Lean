/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Series.GaussianBound
import RicciFlow.MeasureTheory.Integral.MetricAnnuli
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Gaussian weighted integrals from tail concentration

This is the metric-measure step at the end of Bamler III,
`Prop_inheriting_bounds`. The constant is chosen before the space and metric,
and is uniform over the measure, points, and nonnegative Lipschitz function.
The geometric heat-kernel estimates producing the tail bound remain separate inputs.
-/

universe u

namespace MeasureTheory

open Metric Real
open scoped ENNReal NNReal

/-- Gaussian concentration gives an explicit bound with continuous parameter
dependence, uniform over the space, measure, points and Lipschitz function. -/
theorem lintegral_exp_sq_le_gaussian_tail_bound {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] {l : ℝ} (hl₀ : 0 < l) (hl₁ : l < 1)
    (c : ℝ≥0) (hc : 0 < c) {D A K : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A) (hK : 0 < K) :
      ∀ (μ : Measure X) (z p : X) (w : X → ℝ),
      LipschitzWith c w → (∀ x, 0 ≤ w x) → dist p z ≤ D →
      (∀ j : ℕ, μ (ball z j)ᶜ ≤ ENNReal.ofReal
        (K * exp (-2 * (l / (1 - l)) * ((c : ℝ) * j) ^ 2))) →
      (∫⁻ x, ENNReal.ofReal (exp (-(w x) ^ 2 + A * dist x z)) ∂μ) ≤
        ENNReal.ofReal ((K * gaussianAnnularConstant l c (c * D) A) *
          exp (-l * (w p) ^ 2)) := by
  let C₀ := gaussianAnnularConstant l c (c * D) A
  have hsum (a : ℝ) (ha : 0 ≤ a) := gaussian_annular_sum_bound hl₀ hl₁
    (show 0 < (c : ℝ) from hc) (show 0 ≤ (c : ℝ) * D by positivity) A ha
  intro μ z p w hw hw₀ hp htail
  let q := l / (1 - l)
  let f := fun j : ℕ ↦ exp (-(max (w p - c * j - c * D) 0) ^ 2 + A * j -
    2 * q * (c * j - c) ^ 2)
  let B := fun j : ℕ ↦ ENNReal.ofReal
    (exp (-(max (w p - c * (j + 1) - c * D) 0) ^ 2 + A * (j + 1)))
  have hlocal (j : ℕ) (x : X) (hx : x ∈ ball z (j + 1) \ ball z j) :
      ENNReal.ofReal (exp (-(w x) ^ 2 + A * dist x z)) ≤ B j := by
    apply ENNReal.ofReal_le_ofReal
    apply exp_monotone
    have hdist : dist p x ≤ D + (j + 1) := by
      have ht := dist_triangle p z x
      rw [dist_comm z x] at ht
      have hx' : dist x z < j + 1 := hx.1
      linarith
    have hlow : max (w p - c * (j + 1) - c * D) 0 ≤ w x := by
      apply max_le
      · have h := hw.le_add_mul p x
        have hm := mul_le_mul_of_nonneg_left hdist c.coe_nonneg
        nlinarith
      · exact hw₀ x
    have hsquare := (sq_le_sq₀ (le_max_right _ _) (hw₀ x)).mpr hlow
    have hlin := mul_le_mul_of_nonneg_left (le_of_lt hx.1) hA
    linarith
  have hproduct (j : ℕ) : B j * μ (ball z j)ᶜ ≤ ENNReal.ofReal K * ENNReal.ofReal (f (j + 1)) := by
    calc
      _ ≤ B j * ENNReal.ofReal (K * exp (-2 * q * ((c : ℝ) * j) ^ 2)) :=
        mul_le_mul_right (htail j) _
      _ = ENNReal.ofReal K * ENNReal.ofReal (f (j + 1)) := by
        dsimp [B, f]
        simp only [Nat.cast_add, Nat.cast_one]
        rw [← ENNReal.ofReal_mul (exp_nonneg _), ← ENNReal.ofReal_mul hK.le]
        congr 1
        rw [mul_left_comm, ← exp_add]
        congr 1
        congr 1
        ring
  obtain ⟨hfs, hfbound⟩ := hsum (w p) (hw₀ p)
  calc
    _ ≤ ∑' j : ℕ, B j * μ (ball z j)ᶜ := lintegral_le_tsum_annular_bound μ z _ B hlocal
    _ ≤ ∑' j : ℕ, ENNReal.ofReal K * ENNReal.ofReal (f (j + 1)) :=
      ENNReal.tsum_le_tsum hproduct
    _ = ENNReal.ofReal K * ∑' j : ℕ, ENNReal.ofReal (f (j + 1)) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal K * ∑' j : ℕ, ENNReal.ofReal (f j) :=
      mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective
        (f := fun j : ℕ ↦ j + 1) (fun _ _ h ↦ Nat.add_right_cancel h)
        (fun j ↦ ENNReal.ofReal (f j))) _
    _ = ENNReal.ofReal K * ENNReal.ofReal (∑' j : ℕ, f j) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun j ↦ exp_nonneg _) hfs]
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal (C₀ * exp (-l * (w p) ^ 2)) :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal hfbound) _
    _ = ENNReal.ofReal (K * C₀ * exp (-l * (w p) ^ 2)) := by
      rw [← ENNReal.ofReal_mul hK.le, mul_assoc]

/-- Existential form of the explicit bound, with the constant preceding the
space and metric. -/
theorem exists_lintegral_exp_sq_le_of_gaussian_tail_uniform {l : ℝ} (hl₀ : 0 < l) (hl₁ : l < 1)
    (c : ℝ≥0) (hc : 0 < c) {D A K : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A) (hK : 0 < K) :
    ∃ C > 0, ∀ (X : Type u) [PseudoMetricSpace X] [MeasurableSpace X],
      ∀ (μ : Measure X) (z p : X) (w : X → ℝ),
      LipschitzWith c w → (∀ x, 0 ≤ w x) → dist p z ≤ D →
      (∀ j : ℕ, μ (ball z j)ᶜ ≤ ENNReal.ofReal
        (K * exp (-2 * (l / (1 - l)) * ((c : ℝ) * j) ^ 2))) →
      (∫⁻ x, ENNReal.ofReal (exp (-(w x) ^ 2 + A * dist x z)) ∂μ) ≤
        ENNReal.ofReal (C * exp (-l * (w p) ^ 2)) := by
  refine ⟨K * gaussianAnnularConstant l c (c * D) A,
    mul_pos hK (gaussianAnnularConstant_pos _ _ _ _), ?_⟩
  intro X _ _
  exact lintegral_exp_sq_le_gaussian_tail_bound hl₀ hl₁ c hc hD hA hK

/-- Real-valued explicit bound, with integrability proved from the same
majorant. The measurable structure is the underlying Borel structure. -/
theorem integral_exp_sq_le_gaussian_tail_bound {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {l : ℝ} (hl₀ : 0 < l) (hl₁ : l < 1)
    (c : ℝ≥0) (hc : 0 < c) {D A K : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A) (hK : 0 < K) :
      ∀ (μ : Measure X) (z p : X) (w : X → ℝ),
      LipschitzWith c w → (∀ x, 0 ≤ w x) → dist p z ≤ D →
      (∀ j : ℕ, μ (ball z j)ᶜ ≤ ENNReal.ofReal
        (K * exp (-2 * (l / (1 - l)) * ((c : ℝ) * j) ^ 2))) →
      Integrable (fun x ↦ exp (-(w x) ^ 2 + A * dist x z)) μ ∧
      (∫ x, exp (-(w x) ^ 2 + A * dist x z) ∂μ) ≤
        (K * gaussianAnnularConstant l c (c * D) A) * exp (-l * (w p) ^ 2) := by
  intro μ z p w hw hw₀ hp htail
  have hb := lintegral_exp_sq_le_gaussian_tail_bound hl₀ hl₁ c hc hD hA hK
    μ z p w hw hw₀ hp htail
  have hnonneg : ∀ x, 0 ≤ exp (-(w x) ^ 2 + A * dist x z) := fun _ ↦ exp_nonneg _
  have hcont : Continuous (fun x ↦ exp (-(w x) ^ 2 + A * dist x z)) :=
    ((hw.continuous.pow 2).neg.add
      (continuous_const.mul (continuous_id.dist continuous_const))).rexp
  refine ⟨⟨hcont.aestronglyMeasurable, ?_⟩, ?_⟩
  · exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnonneg)).mpr
      (hb.trans_lt ENNReal.ofReal_lt_top)
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnonneg)
      hcont.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg
        (mul_pos hK (gaussianAnnularConstant_pos _ _ _ _)).le (exp_nonneg _)))

/-- Existential real-integral estimate, uniform before the space and metric. -/
theorem exists_integral_exp_sq_le_of_gaussian_tail_uniform {l : ℝ} (hl₀ : 0 < l) (hl₁ : l < 1)
    (c : ℝ≥0) (hc : 0 < c) {D A K : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A) (hK : 0 < K) :
    ∃ C > 0, ∀ (X : Type u) [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X],
      ∀ (μ : Measure X) (z p : X) (w : X → ℝ),
      LipschitzWith c w → (∀ x, 0 ≤ w x) → dist p z ≤ D →
      (∀ j : ℕ, μ (ball z j)ᶜ ≤ ENNReal.ofReal
        (K * exp (-2 * (l / (1 - l)) * ((c : ℝ) * j) ^ 2))) →
      Integrable (fun x ↦ exp (-(w x) ^ 2 + A * dist x z)) μ ∧
      (∫ x, exp (-(w x) ^ 2 + A * dist x z) ∂μ) ≤ C * exp (-l * (w p) ^ 2) := by
  refine ⟨K * gaussianAnnularConstant l c (c * D) A,
    mul_pos hK (gaussianAnnularConstant_pos _ _ _ _), ?_⟩
  intro X _ _ _
  exact integral_exp_sq_le_gaussian_tail_bound hl₀ hl₁ c hc hD hA hK

/-- Specialization of the uniform estimate to a fixed metric space. -/
theorem exists_lintegral_exp_sq_le_of_gaussian_tail {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] {l : ℝ} (hl₀ : 0 < l) (hl₁ : l < 1)
    (c : ℝ≥0) (hc : 0 < c) {D A K : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A) (hK : 0 < K) :
    ∃ C > 0, ∀ (μ : Measure X) (z p : X) (w : X → ℝ),
      LipschitzWith c w → (∀ x, 0 ≤ w x) → dist p z ≤ D →
      (∀ j : ℕ, μ (ball z j)ᶜ ≤ ENNReal.ofReal
        (K * exp (-2 * (l / (1 - l)) * ((c : ℝ) * j) ^ 2))) →
      (∫⁻ x, ENNReal.ofReal (exp (-(w x) ^ 2 + A * dist x z)) ∂μ) ≤
        ENNReal.ofReal (C * exp (-l * (w p) ^ 2)) := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_exp_sq_le_of_gaussian_tail_uniform hl₀ hl₁ c hc hD hA hK
  exact ⟨C, hC, h X⟩

/-- Specialization of the uniform estimate to a fixed metric space. -/
theorem exists_integral_exp_sq_le_of_gaussian_tail {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {l : ℝ} (hl₀ : 0 < l) (hl₁ : l < 1)
    (c : ℝ≥0) (hc : 0 < c) {D A K : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A) (hK : 0 < K) :
    ∃ C > 0, ∀ (μ : Measure X) (z p : X) (w : X → ℝ),
      LipschitzWith c w → (∀ x, 0 ≤ w x) → dist p z ≤ D →
      (∀ j : ℕ, μ (ball z j)ᶜ ≤ ENNReal.ofReal
        (K * exp (-2 * (l / (1 - l)) * ((c : ℝ) * j) ^ 2))) →
      Integrable (fun x ↦ exp (-(w x) ^ 2 + A * dist x z)) μ ∧
      (∫ x, exp (-(w x) ^ 2 + A * dist x z) ∂μ) ≤ C * exp (-l * (w p) ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_integral_exp_sq_le_of_gaussian_tail_uniform hl₀ hl₁ c hc hD hA hK
  exact ⟨C, hC, h X⟩

end MeasureTheory
