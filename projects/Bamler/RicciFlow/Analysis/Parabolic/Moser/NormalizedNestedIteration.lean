/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.Moser.Core.Iteration

/-! # Pointwise bounds from normalized actual nested-cylinder moments -/
noncomputable section
open Set MeasureTheory
open DifferentialGeometry.Analysis.Parabolic.Moser
namespace RicciFlow.Analysis.Parabolic

/-- Actual normalized moments on nested measurable sets give a pointwise
bound on every common open inner set. The positive normalization is implemented
by scaling the actual measure, so no volume factor is lost in the infinite
exponent limit and no finite measure on the ambient space is required. -/
theorem normalized_nested_moser_bound
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] {U : Set X}
    [IsFiniteMeasure (μ.restrict U)] (hU : IsOpen U)
    (n : ℕ) [NeZero n] {p₀ N B A : ℝ}
    (hp₀ : 0 < p₀) (hN : 0 < N) (hB : 1 ≤ B) (hA : 1 ≤ A)
    {Q : ℕ → Set X} (hUQ : ∀ k, U ⊆ Q k)
    {f : X → ℝ} (hf : ContinuousOn f U) (hfn : ∀ x, 0 ≤ f x)
    (hi : ∀ k, IntegrableOn (fun x => f x ^ parabolicMoserExponent n p₀ k) (Q k) μ)
    (hstep : ∀ k,
      (∫ x in Q (k + 1), f x ^ parabolicMoserExponent n p₀ (k + 1) ∂μ) / N ≤
        B * ((A * 16 ^ k) *
          ((∫ x in Q k, f x ^ parabolicMoserExponent n p₀ k ∂μ) / N)) ^
          parabolicMoserGain n) :
    ∀ x ∈ U, f x ≤
      Real.exp (∑' k, moserIterationCost (parabolicMoserDecay n)
        ((parabolicMoserDecay n * Real.log B + Real.log A) / p₀)
        (Real.log 16 / p₀) k) *
      ((∫ x in Q 0, f x ^ p₀ ∂μ) / N) ^ (1 / p₀) := by
  let ρ : Measure X := ENNReal.ofReal N⁻¹ • μ
  let : ρ.IsOpenPosMeasure := Measure.isOpenPosMeasure_smul μ
    (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hN))
  have hρU : ρ.restrict U = ENNReal.ofReal N⁻¹ • μ.restrict U := Measure.restrict_smul _ _ _
  let : IsFiniteMeasure (ρ.restrict U) := by
    rw [hρU]
    exact ⟨by simpa only [Measure.smul_apply, smul_eq_mul] using
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (μ.restrict U) univ)⟩
  let m := fun k => (∫ x in Q k, f x ^ parabolicMoserExponent n p₀ k ∂μ) / N
  have hm (k : ℕ) : 0 ≤ m k :=
    div_nonneg (integral_nonneg (fun x => Real.rpow_nonneg (hfn x) _)) hN.le
  have hiρ (k : ℕ) : IntegrableOn (fun x => f x ^ parabolicMoserExponent n p₀ k) (Q k) ρ := by
    dsimp only [IntegrableOn, ρ]
    rw [Measure.restrict_smul]
    exact (hi k).smul_measure ENNReal.ofReal_ne_top
  have he (k : ℕ) : (∫ x in Q k, f x ^ parabolicMoserExponent n p₀ k ∂ρ) = m k := by
    dsimp only [ρ]
    rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hN.le)]
    simp only [smul_eq_mul, m, div_eq_mul_inv, mul_comm]
  have hlim := local_boundedness_on_open_of_moser_iteration (n := n) (μ := ρ) hU hp₀ hf hfn
    (fun k => (hiρ k).mono_set (hUQ k)) (Real.rpow_nonneg (hm 0) _)
    (parabolicMoserDecay_pos n).le (parabolicMoserDecay_lt_one n)
    (div_nonneg (add_nonneg (mul_nonneg (parabolicMoserDecay_pos n).le (Real.log_nonneg hB))
      (Real.log_nonneg hA)) hp₀.le)
    (div_nonneg (Real.log_nonneg (by norm_num)) hp₀.le)
    (fun k => Real.rpow_le_rpow (integral_nonneg (fun x => Real.rpow_nonneg (hfn x) _))
      ((setIntegral_mono_set (hiρ k) (Filter.Eventually.of_forall
        (fun x => Real.rpow_nonneg (hfn x) _))
        (Filter.Eventually.of_forall (hUQ k))).trans_eq (he k))
      (div_nonneg zero_le_one (parabolicMoserExponent_pos n hp₀ k).le))
    (fun k => normalized_moser_step n hp₀ hB hA (hm k) (hm (k + 1)) k (hstep k))
  simpa only [m, parabolicMoserExponent_zero] using hlim

end RicciFlow.Analysis.Parabolic
