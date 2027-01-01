/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.GaussianReduction

/-!
# Gaussian-profile quantiles of comparable measures

Let `Φ` be the profile `gaussianProfile` and let `α, β` be probability measures with
`α ≤ A β` and `β ≤ A α` for a real `A ≥ 1`. For `u` with values in `[0, 1]`, the profile
preimages of `∫ u dα` and `∫ u dβ` differ by at most `4 + 2 log A`
(`abs_sub_le_of_gaussianProfile_eq_integral`). This is the quantitative input for verifying
Bamler's Gaussian regularization law (journal Definition 3.1(6)) for kernels whose rows are
comparable, used in `HeatIntegrabilityCounterexample.lean`.

The proof compares Gaussian densities. For `c > 0` the shifted density
`exp (-(y + c)^2 / 4)` dominates `A exp (-y^2 / 4)` when `2 c y + c^2 + 4 log A ≤ 0`, and is
dominated by `A⁻¹ exp (-y^2 / 4)` when `4 log A ≤ 2 c y + c^2`. Integrating over half-lines
gives `A Φ(z) ≤ Φ(z + c)` for small `z` and `A (1 - Φ(z + c)) ≤ 1 - Φ(z)` for large `z`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace Bamler

/-- The density of the profile distribution with mean `m`. -/
private theorem gaussianPDFReal_two (m y : ℝ) :
    gaussianPDFReal m 2 y = (Real.sqrt (2 * Real.pi * 2))⁻¹ * Real.exp (-(y - m) ^ 2 / 4) := by
  rw [gaussianPDFReal_def]
  norm_num

/-- Masses of the profile distribution are integrals of its density. -/
private theorem gaussianReal_two_real_eq (m : ℝ) (s : Set ℝ) :
    (gaussianReal m 2).real s = ∫ y in s, gaussianPDFReal m 2 y := by
  rw [measureReal_def, gaussianReal_apply_eq_integral m (by norm_num : (2 : ℝ≥0) ≠ 0)]
  exact ENNReal.toReal_ofReal (integral_nonneg fun y => gaussianPDFReal_nonneg m 2 y)

/-- Shifting the profile distribution. -/
private theorem gaussianReal_two_shift (c : ℝ) (s : Set ℝ) (hs : MeasurableSet s) :
    (gaussianReal (-c) 2).real s = (gaussianReal 0 2).real ((· + -c) ⁻¹' s) := by
  have h := gaussianReal_map_add_const (μ := 0) (v := 2) (-c)
  rw [zero_add] at h
  rw [← h, measureReal_def, measureReal_def, Measure.map_apply (by fun_prop) hs]

/-- The profile at a shifted point is a lower half-line mass of the shifted distribution. -/
private theorem gaussianProfile_add_eq (z c : ℝ) :
    gaussianProfile (z + c) = (gaussianReal (-c) 2).real (Iic z) := by
  rw [gaussianReal_two_shift c _ measurableSet_Iic, gaussianProfile, cdf_eq_real]
  congr 1
  ext y
  simp only [mem_Iic, mem_preimage]
  constructor <;> intro h <;> linarith

/-- The upper tail at a shifted point is an upper half-line mass of the shifted
distribution. -/
private theorem one_sub_gaussianProfile_add_eq (z c : ℝ) :
    1 - gaussianProfile (z + c) = (gaussianReal (-c) 2).real (Ioi z) := by
  rw [gaussianProfile_add_eq, ← compl_Iic, measureReal_compl measurableSet_Iic]
  simp

/-- For `c > 0` and `2 c z + c^2 + 4 log A ≤ 0`, the profile satisfies `A Φ(z) ≤ Φ(z + c)`. -/
theorem mul_gaussianProfile_le_gaussianProfile_add {A c z : ℝ} (hA : 0 < A) (hc : 0 < c)
    (hz : 2 * c * z + c ^ 2 + 4 * Real.log A ≤ 0) :
    A * gaussianProfile z ≤ gaussianProfile (z + c) := by
  have h0 : gaussianProfile z = (gaussianReal (-0) 2).real (Iic z) := by
    rw [← gaussianProfile_add_eq, add_zero]
  rw [h0, gaussianProfile_add_eq, gaussianReal_two_real_eq, gaussianReal_two_real_eq,
    ← integral_const_mul]
  refine setIntegral_mono_on ((integrable_gaussianPDFReal _ _).integrableOn.const_mul A)
    (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Iic fun y hy => ?_
  rw [gaussianPDFReal_two, gaussianPDFReal_two, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.exp_log hA, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hy : 2 * c * y ≤ 2 * c * z := mul_le_mul_of_nonneg_left hy (by positivity)
  nlinarith

/-- For `c > 0` and `4 log A ≤ 2 c z + c^2`, the profile satisfies
`A (1 - Φ(z + c)) ≤ 1 - Φ(z)`. -/
theorem mul_one_sub_gaussianProfile_add_le {A c z : ℝ} (hA : 0 < A) (hc : 0 < c)
    (hz : 4 * Real.log A ≤ 2 * c * z + c ^ 2) :
    A * (1 - gaussianProfile (z + c)) ≤ 1 - gaussianProfile z := by
  have h0 : 1 - gaussianProfile z = (gaussianReal (-0) 2).real (Ioi z) := by
    rw [← one_sub_gaussianProfile_add_eq, add_zero]
  rw [h0, one_sub_gaussianProfile_add_eq, gaussianReal_two_real_eq, gaussianReal_two_real_eq,
    ← integral_const_mul]
  refine setIntegral_mono_on ((integrable_gaussianPDFReal _ _).integrableOn.const_mul A)
    (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Ioi fun y hy => ?_
  rw [gaussianPDFReal_two, gaussianPDFReal_two, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.exp_log hA, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hy : 2 * c * z ≤ 2 * c * y := mul_le_mul_of_nonneg_left (le_of_lt hy) (by positivity)
  nlinarith

/-- For `A ≥ 1` the profile shifted by `4 + 2 log A` dominates either `A Φ(z)` or
`1 - (1 - Φ(z)) / A`. -/
theorem gaussianProfile_add_ge_of_one_le {A : ℝ} (hA : 1 ≤ A) (z : ℝ) :
    A * gaussianProfile z ≤ gaussianProfile (z + (4 + 2 * Real.log A)) ∨
      1 - (1 - gaussianProfile z) / A ≤ gaussianProfile (z + (4 + 2 * Real.log A)) := by
  have hA0 : 0 < A := lt_of_lt_of_le one_pos hA
  have hlog : 0 ≤ Real.log A := Real.log_nonneg hA
  rcases le_total z (-1 - Real.log A) with hz | hz
  · left
    have h2 := mul_gaussianProfile_le_gaussianProfile_add (c := 2) (z := z) hA0 two_pos
      (by nlinarith)
    exact h2.trans (strictMono_gaussianProfile.monotone (by linarith))
  · right
    set C := 4 + 2 * Real.log A with hC
    have hCpos : 0 < C := by positivity
    have hzC : 2 * C * (-1 - Real.log A) ≤ 2 * C * z :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    have h := mul_one_sub_gaussianProfile_add_le (c := C) (z := z) hA0 hCpos (by nlinarith)
    have h' : 1 - gaussianProfile (z + C) ≤ (1 - gaussianProfile z) / A := by
      rw [le_div_iff₀ hA0]
      linarith
    linarith

/-- If `α ≤ A β` and `β ≤ A α`, then for `u` with values in `[0, 1]` the profile preimages
of the two integrals satisfy `z_α ≤ z_β + 4 + 2 log A`. -/
theorem le_add_of_gaussianProfile_eq_integral {X : Type*} [MeasurableSpace X]
    {α β : Measure X} [IsProbabilityMeasure α] [IsProbabilityMeasure β] {A : ℝ} (hA : 1 ≤ A)
    (hαβ : α ≤ ENNReal.ofReal A • β) (hβα : β ≤ ENNReal.ofReal A • α) {u : X → ℝ}
    (hu : Measurable u) (hu01 : ∀ y, u y ∈ Icc (0 : ℝ) 1) {zα zβ : ℝ}
    (hα : gaussianProfile zα = ∫ y, u y ∂α) (hβ : gaussianProfile zβ = ∫ y, u y ∂β) :
    zα ≤ zβ + (4 + 2 * Real.log A) := by
  have hA0 : 0 < A := lt_of_lt_of_le one_pos hA
  have hint (μ : Measure X) [IsFiniteMeasure μ] : Integrable u μ :=
    Integrable.of_bound hu.aestronglyMeasurable 1 (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hu01 y).1, (hu01 y).2])
  have hint' (μ : Measure X) [IsFiniteMeasure μ] : Integrable (fun y => 1 - u y) μ :=
    (integrable_const 1).sub (hint μ)
  have hq : (∫ y, u y ∂α) ≤ A * ∫ y, u y ∂β := by
    calc (∫ y, u y ∂α) ≤ ∫ y, u y ∂(ENNReal.ofReal A • β) :=
          integral_mono_measure hαβ (ae_of_all _ fun y => (hu01 y).1)
            ((hint β).smul_measure ENNReal.ofReal_ne_top)
      _ = A * ∫ y, u y ∂β := by
          rw [integral_smul_measure, ENNReal.toReal_ofReal hA0.le, smul_eq_mul]
  have hp : (∫ y, (1 - u y) ∂β) ≤ A * ∫ y, (1 - u y) ∂α := by
    calc (∫ y, (1 - u y) ∂β) ≤ ∫ y, (1 - u y) ∂(ENNReal.ofReal A • α) :=
          integral_mono_measure hβα (ae_of_all _ fun y => sub_nonneg.mpr (hu01 y).2)
            ((hint' α).smul_measure ENNReal.ofReal_ne_top)
      _ = A * ∫ y, (1 - u y) ∂α := by
          rw [integral_smul_measure, ENNReal.toReal_ofReal hA0.le, smul_eq_mul]
  rw [integral_sub (integrable_const 1) (hint β), integral_sub (integrable_const 1) (hint α)]
    at hp
  simp only [integral_const, probReal_univ, one_smul] at hp
  rw [← hα, ← hβ] at hq
  rw [← hα, ← hβ] at hp
  apply strictMono_gaussianProfile.le_iff_le.mp
  rcases gaussianProfile_add_ge_of_one_le hA zβ with h | h
  · exact hq.trans h
  · refine le_trans ?_ h
    have : (1 - gaussianProfile zβ) / A ≤ 1 - gaussianProfile zα := by
      rw [div_le_iff₀ hA0]
      linarith
    linarith

/-- If `α ≤ A β` and `β ≤ A α`, then for `u` with values in `[0, 1]` the profile preimages
of the two integrals differ by at most `4 + 2 log A`. -/
theorem abs_sub_le_of_gaussianProfile_eq_integral {X : Type*} [MeasurableSpace X]
    {α β : Measure X} [IsProbabilityMeasure α] [IsProbabilityMeasure β] {A : ℝ} (hA : 1 ≤ A)
    (hαβ : α ≤ ENNReal.ofReal A • β) (hβα : β ≤ ENNReal.ofReal A • α) {u : X → ℝ}
    (hu : Measurable u) (hu01 : ∀ y, u y ∈ Icc (0 : ℝ) 1) {zα zβ : ℝ}
    (hα : gaussianProfile zα = ∫ y, u y ∂α) (hβ : gaussianProfile zβ = ∫ y, u y ∂β) :
    |zα - zβ| ≤ 4 + 2 * Real.log A := by
  rw [abs_le]
  constructor
  · linarith [le_add_of_gaussianProfile_eq_integral hA hβα hαβ hu hu01 hβ hα]
  · linarith [le_add_of_gaussianProfile_eq_integral hA hαβ hβα hu hu01 hα hβ]

/-- If `m ≤ f ≤ M` almost everywhere for a probability measure, then any profile preimage of
`∫ Φ ∘ f` lies in `[m, M]`. -/
theorem mem_Icc_of_gaussianProfile_eq_integral {X : Type*} [MeasurableSpace X]
    {α : Measure X} [IsProbabilityMeasure α] {f : X → ℝ} (hf : Measurable f) {m M : ℝ}
    (hfm : ∀ᵐ y ∂α, f y ∈ Icc m M) {z : ℝ}
    (hz : gaussianProfile z = ∫ y, gaussianProfile (f y) ∂α) : z ∈ Icc m M := by
  have hm : Measurable fun y => gaussianProfile (f y) :=
    continuous_gaussianProfile.measurable.comp hf
  have hint : Integrable (fun y => gaussianProfile (f y)) α :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;>
        linarith [(gaussianProfile_mem_Ioo (f y)).1, (gaussianProfile_mem_Ioo (f y)).2])
  constructor
  · apply strictMono_gaussianProfile.le_iff_le.mp
    rw [hz]
    calc gaussianProfile m = ∫ _, gaussianProfile m ∂α := by simp
      _ ≤ _ := integral_mono_ae (integrable_const _) hint (hfm.mono fun y hy =>
          strictMono_gaussianProfile.monotone hy.1)
  · apply strictMono_gaussianProfile.le_iff_le.mp
    rw [hz]
    calc (∫ y, gaussianProfile (f y) ∂α) ≤ ∫ _, gaussianProfile M ∂α :=
          integral_mono_ae hint (integrable_const _) (hfm.mono fun y hy =>
            strictMono_gaussianProfile.monotone hy.2)
      _ = gaussianProfile M := by simp

end Bamler
