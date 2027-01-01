/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.SignedGaussianChain
import RicciFlow.Analysis.Integration.OrderedTimeSimplex

/-!
# Signed Gaussian chains integrated over their actual ordered times

One seed factor and n residual factors retain exactly n residual time powers.
The spatial measures may depend on the entire time tuple. Measurability of the
actual spatial integral is the only joint time-regularity input here.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Finset
open scoped ENNReal BigOperators
namespace HeatKernel

/-- Natural-number indexing of the original finite ordered edge gaps. -/
def orderedTimeGapAt (n : ℕ) (s t : ℝ) (v : Fin n → ℝ) (i : ℕ) : ℝ :=
  if hi : i < n + 1 then orderedTimeGap n s t v ⟨i, hi⟩ else 0

/-- On every actual edge, natural-number indexing preserves the original gap. -/
@[simp]
theorem orderedTimeGapAt_fin (n : ℕ) (s t : ℝ) (v : Fin n → ℝ) (i : Fin (n + 1)) :
    orderedTimeGapAt n s t v i.val = orderedTimeGap n s t v i := by
  simp only [orderedTimeGapAt, dite_eq_left i.isLt]

/-- One seed coefficient followed by the n residual time powers. -/
def seededResidualCoefficient (N : ℕ) (B : ℝ) (h : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then B else B * h i ^ N

/-- The exact coefficient product keeps n residual powers for n intermediate times. -/
theorem prod_seededResidualCoefficient_le (n N : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (s t : ℝ) (v : Fin n → ℝ) (hv : v ∈ orderedTimeSimplex n s t) :
    (∏ i : Fin (n + 1), seededResidualCoefficient N B (orderedTimeGapAt n s t v) i.val) ≤
      B ^ (n + 1) * (t - s) ^ (n * N) := by
  rw [Fin.prod_univ_succ]
  simp only [seededResidualCoefficient, Fin.val_zero, ite_true,
    Fin.val_succ, Nat.succ_ne_zero, ite_false, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have he : (∏ i : Fin n, orderedTimeGapAt n s t v (i.val + 1) ^ N) =
      ∏ i : Fin n, orderedTimeGap n s t v i.succ ^ N := by
    apply Finset.prod_congr rfl
    exact fun i _ => congrArg (fun r : ℝ => r ^ N) (orderedTimeGapAt_fin n s t v i.succ)
  rw [he]
  calc
    _ ≤ B * (B ^ n * (t - s) ^ (n * N)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (prod_orderedTimeGap_pow_le n N s t v hv)
          (pow_nonneg hB n)) hB
    _ = _ := by rw [pow_succ]; ring

/-- Integrate the actual signed spatial products over their actual ordered
times. Both spatial and time integrability are derived, and the exact factorial,
residual time power and single width loss survive. -/
theorem integrable_orderedGaussianChain_and_norm_integral_le
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (n N : ℕ) {s t : ℝ} (hst : s < t)
    (μ : (Fin n → ℝ) → ℕ → Measure X) [∀ v i, SigmaFinite (μ v i)]
    (F : (Fin n → ℝ) → ℕ → X → X → ℝ)
    (hF : ∀ v ∈ orderedTimeSimplex n s t, ∀ i ≤ n, Measurable (Function.uncurry (F v i)))
    {α c A B : ℝ} (hα : 0 ≤ α) (hc : 0 < c) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ v ∈ orderedTimeSimplex n s t, ∀ i ≤ n, ∀ x y,
      ‖F v i x y‖ ≤ seededResidualCoefficient N B (orderedTimeGapAt n s t v) i *
        metricGaussian α c (orderedTimeGapAt n s t v i) x y)
    (hrow : ∀ v ∈ orderedTimeSimplex n s t, ∀ i < n, ∀ x,
      ∫⁻ y, ENNReal.ofReal (metricGaussian α (2 * c) (orderedTimeGapAt n s t v i) x y)
        ∂μ v (i + 1) ≤ ENNReal.ofReal A)
    (hcol : ∀ v ∈ orderedTimeSimplex n s t, ∀ i, 0 < i → i ≤ n → ∀ y,
      ∫⁻ x, ENNReal.ofReal (metricGaussian α (2 * c) (orderedTimeGapAt n s t v i) x y)
        ∂μ v i ≤ ENNReal.ofReal A)
    (x y : X)
    (hmeas : AEStronglyMeasurable
      (fun v => ∫ z : Fin n → X, realKernelChainProduct (F v) n x y z
        ∂Measure.pi (fun i : Fin n => μ v (i.val + 1)))
      ((Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict (orderedTimeSimplex n s t))) :
    (∀ v ∈ orderedTimeSimplex n s t,
      Integrable (realKernelChainProduct (F v) n x y)
        (Measure.pi (fun i : Fin n => μ v (i.val + 1)))) ∧
    IntegrableOn (fun v => ∫ z : Fin n → X, realKernelChainProduct (F v) n x y z
      ∂Measure.pi (fun i : Fin n => μ v (i.val + 1)))
      (orderedTimeSimplex n s t) (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))) ∧
    ‖∫ v in orderedTimeSimplex n s t,
      (∫ z : Fin n → X, realKernelChainProduct (F v) n x y z
        ∂Measure.pi (fun i : Fin n => μ v (i.val + 1)))
      ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ))‖ ≤
      B ^ (n + 1) * A ^ n * (n + 1 : ℝ) ^ α * (t - s) ^ (n * (N + 1)) /
        (n.factorial : ℝ) * metricGaussian α (2 * c) (t - s) x y := by
  let G := metricGaussian α (2 * c) (t - s) x y
  have hG : 0 ≤ G := (metricGaussian_pos α (2 * c) (sub_pos.mpr hst) x y).le
  let D := B ^ (n + 1) * A ^ n * (n + 1 : ℝ) ^ α * (t - s) ^ (n * N) * G
  have hsp (v : Fin n → ℝ) (hv : v ∈ orderedTimeSimplex n s t) :
      Integrable (realKernelChainProduct (F v) n x y)
        (Measure.pi (fun i : Fin n => μ v (i.val + 1))) ∧
      ‖∫ z : Fin n → X, realKernelChainProduct (F v) n x y z
        ∂Measure.pi (fun i : Fin n => μ v (i.val + 1))‖ ≤ D := by
    have hh (i : ℕ) (hi : i ≤ n) : 0 < orderedTimeGapAt n s t v i := by
      simpa only [orderedTimeGapAt, dite_eq_left (Nat.lt_succ_of_le hi)] using
        orderedTimeGap_pos n s t v hv ⟨i, Nat.lt_succ_of_le hi⟩
    have hb (i : ℕ) (hi : i ≤ n) :
        0 ≤ seededResidualCoefficient N B (orderedTimeGapAt n s t v) i := by
      unfold seededResidualCoefficient
      split_ifs
      · exact hB
      · exact mul_nonneg hB (pow_nonneg (hh i hi).le N)
    obtain ⟨hfi, hbi⟩ := integrable_realKernelChainProduct_and_norm_integral_le
      (μ v) (F v) n (hF v hv) (orderedTimeGapAt n s t v)
      (seededResidualCoefficient N B (orderedTimeGapAt n s t v)) hh hb hα hc hA
      (hbound v hv) (hrow v hv) (hcol v hv) x y
    have hs : (∑ i : Fin (n + 1), orderedTimeGapAt n s t v i.val) = t - s := by
      simp only [orderedTimeGapAt_fin, sum_orderedTimeGap]
    rw [hs] at hbi
    refine ⟨hfi, hbi.trans ?_⟩
    calc
      _ ≤ (B ^ (n + 1) * (t - s) ^ (n * N)) * A ^ n * (n + 1 : ℝ) ^ α * G := by
        gcongr
        exact prod_seededResidualCoefficient_le n N hB s t v hv
      _ = D := by dsimp only [D]; ring
  obtain ⟨hti, hti_bound⟩ := integrableOn_orderedTimeSimplex_and_norm_integral_le
    n hst _ hmeas D (fun v hv => (hsp v hv).2)
  refine ⟨fun v hv => (hsp v hv).1, hti, hti_bound.trans_eq ?_⟩
  dsimp only [D, G]
  simp only [Nat.mul_add, Nat.mul_one, pow_add]
  ring

end HeatKernel
