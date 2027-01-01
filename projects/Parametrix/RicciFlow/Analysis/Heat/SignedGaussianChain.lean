/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.GaussianConvolution

/-!
# Signed kernel chains dominated by a fixed Gaussian chain

The factors may change sign and have different coefficients. Integrability of
their actual finite product is derived before its signed integral is estimated.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open scoped ENNReal
namespace HeatKernel

/-- The actual signed product along a finite tuple with both endpoints inserted. -/
def realKernelChainProduct {X : Type*} (F : ℕ → X → X → ℝ)
    (n : ℕ) (x y : X) (v : Fin n → X) : ℝ :=
  let z : Fin (n + 2) → X := Fin.cons x (Fin.snoc v y)
  ∏ i : Fin (n + 1), F i.val (z i.castSucc) (z i.succ)

/-- Measurability belongs to the actual signed product on the finite vertex space. -/
theorem measurable_realKernelChainProduct {X : Type*} [MeasurableSpace X]
    (F : ℕ → X → X → ℝ) (n : ℕ)
    (hF : ∀ i ≤ n, Measurable (Function.uncurry (F i))) (x y : X) :
    Measurable (realKernelChainProduct F n x y) := by
  have hv : Measurable (fun v : Fin n → X =>
      (Fin.cons x (Fin.snoc v y) : Fin (n + 2) → X)) := by
    apply measurable_pi_iff.mpr
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [Fin.cons_zero] using (measurable_const : Measurable (fun _ : Fin n → X => x))
    · simp only [Fin.cons_succ]
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [Fin.snoc_last] using
          (measurable_const : Measurable (fun _ : Fin n → X => y))
      · simpa only [Fin.snoc_castSucc] using (measurable_pi_apply i :
          Measurable (fun v : Fin n → X => v i))
  apply Finset.measurable_prod
  intro i _
  exact (hF i.val (Nat.le_of_lt_succ i.isLt)).comp
    (((measurable_pi_apply i.castSucc).comp hv).prodMk
      ((measurable_pi_apply i.succ).comp hv))

/-- Separate coefficients factor out once, while all original Gaussian factors
retain their original edge times and width. -/
theorem norm_realKernelChainProduct_le {X : Type*} [PseudoMetricSpace X]
    (F : ℕ → X → X → ℝ) (n : ℕ) (h b : ℕ → ℝ) (α c : ℝ)
    (hbound : ∀ i ≤ n, ∀ x y,
      ‖F i x y‖ ≤ b i * metricGaussian α c (h i) x y) (x y : X) (v : Fin n → X) :
    ‖realKernelChainProduct F n x y v‖ ≤
      (∏ i : Fin (n + 1), b i.val) * metricGaussianChainProduct n h α c x y v := by
  let z : Fin (n + 2) → X := Fin.cons x (Fin.snoc v y)
  change ‖∏ i : Fin (n + 1), F i.val (z i.castSucc) (z i.succ)‖ ≤ _
  rw [norm_prod]
  calc
    _ ≤ ∏ i : Fin (n + 1), b i.val *
        metricGaussian α c (h i.val) (z i.castSucc) (z i.succ) := by
      apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
      exact fun i _ => hbound i.val (Nat.le_of_lt_succ i.isLt) _ _
    _ = _ := by rw [prod_mul_distrib]; rfl

/-- Genuine integrability and a signed integral bound for the original chain.
Only the individual doubled-width Gaussian mass bounds are required. -/
theorem integrable_realKernelChainProduct_and_norm_integral_le
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : ℕ → Measure X) [∀ i, SigmaFinite (μ i)]
    (F : ℕ → X → X → ℝ) (n : ℕ)
    (hF : ∀ i ≤ n, Measurable (Function.uncurry (F i)))
    (h b : ℕ → ℝ) (hh : ∀ i ≤ n, 0 < h i) (hb : ∀ i ≤ n, 0 ≤ b i)
    {α c A : ℝ} (hα : 0 ≤ α) (hc : 0 < c) (hA : 0 ≤ A)
    (hbound : ∀ i ≤ n, ∀ x y, ‖F i x y‖ ≤ b i * metricGaussian α c (h i) x y)
    (hrow : ∀ i < n, ∀ x, ∫⁻ y, ENNReal.ofReal (metricGaussian α (2 * c) (h i) x y)
      ∂μ (i + 1) ≤ ENNReal.ofReal A)
    (hcol : ∀ i, 0 < i → i ≤ n → ∀ y,
      ∫⁻ x, ENNReal.ofReal (metricGaussian α (2 * c) (h i) x y) ∂μ i ≤ ENNReal.ofReal A)
    (x y : X) :
    Integrable (realKernelChainProduct F n x y)
      (Measure.pi (fun i : Fin n => μ (i.val + 1))) ∧
    ‖∫ v : Fin n → X, realKernelChainProduct F n x y v
      ∂Measure.pi (fun i : Fin n => μ (i.val + 1))‖ ≤
      (∏ i : Fin (n + 1), b i.val) * A ^ n * (n + 1 : ℝ) ^ α *
        metricGaussian α (2 * c) (∑ i : Fin (n + 1), h i.val) x y := by
  obtain ⟨hGi, hGb⟩ := integrable_metricGaussianChainProduct_and_integral_le
    μ n h hh hα hc hA hrow hcol x y
  let B := ∏ i : Fin (n + 1), b i.val
  have hB : 0 ≤ B := prod_nonneg (fun i _ => hb i.val (Nat.le_of_lt_succ i.isLt))
  have hmajor := hGi.const_mul B
  have hdom := norm_realKernelChainProduct_le F n h b α c hbound x y
  have hfi : Integrable (realKernelChainProduct F n x y)
      (Measure.pi (fun i : Fin n => μ (i.val + 1))) :=
    hmajor.mono' (measurable_realKernelChainProduct F n hF x y).aestronglyMeasurable
      (Filter.Eventually.of_forall hdom)
  refine ⟨hfi, ?_⟩
  calc
    _ ≤ ∫ v : Fin n → X, ‖realKernelChainProduct F n x y v‖
        ∂Measure.pi (fun i : Fin n => μ (i.val + 1)) := norm_integral_le_integral_norm _
    _ ≤ ∫ v : Fin n → X, B * metricGaussianChainProduct n h α c x y v
        ∂Measure.pi (fun i : Fin n => μ (i.val + 1)) :=
      integral_mono_ae hfi.norm hmajor (Filter.Eventually.of_forall hdom)
    _ = B * ∫ v : Fin n → X, metricGaussianChainProduct n h α c x y v
        ∂Measure.pi (fun i : Fin n => μ (i.val + 1)) := integral_const_mul _ _
    _ ≤ B * (A ^ n * (n + 1 : ℝ) ^ α *
        metricGaussian α (2 * c) (∑ i : Fin (n + 1), h i.val) x y) :=
      mul_le_mul_of_nonneg_left hGb hB
    _ = _ := by simp only [mul_assoc, B]

end HeatKernel
