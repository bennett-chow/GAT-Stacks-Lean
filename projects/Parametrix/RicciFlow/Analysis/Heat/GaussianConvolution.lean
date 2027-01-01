/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.GaussianChainBound
import RicciFlow.Analysis.Integration.KernelChainProduct
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Basic.ENNReal.BigOperators

/-!
# Gaussian chain integrals with a single fixed width loss

The finite product measure retains each prescribed intermediate vertex measure.
The mass assumptions concern only individual doubled-width Gaussians.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open scoped ENNReal
namespace HeatKernel

/-- The normalized distance Gaussian, with normalization exponent alpha. -/
def metricGaussian {X : Type*} [PseudoMetricSpace X] (α c h : ℝ) (x y : X) : ℝ :=
  h ^ (-α) * Real.exp (-dist x y ^ 2 / (c * h))

/-- Positive time gives a strictly positive distance Gaussian. -/
theorem metricGaussian_pos {X : Type*} [PseudoMetricSpace X] (α c : ℝ) {h : ℝ}
    (hh : 0 < h) (x y : X) : 0 < metricGaussian α c h x y :=
  mul_pos (Real.rpow_pos_of_pos hh _) (Real.exp_pos _)

/-- The Gaussian is jointly continuous in its two spatial variables. -/
theorem continuous_metricGaussian {X : Type*} [PseudoMetricSpace X] (α c h : ℝ) :
    Continuous (Function.uncurry (metricGaussian (X := X) α c h)) := by
  exact continuous_const.mul (Real.continuous_exp.comp
    (((continuous_fst.dist continuous_snd).pow 2).neg.div_const _))

private theorem finite_chain_cost {X : Type*} [PseudoMetricSpace X]
    (n : ℕ) (z : Fin (n + 2) → X) (h : ℕ → ℝ) (hh : ∀ i ≤ n, 0 < h i) :
    dist (z 0) (z (Fin.last (n + 1))) ^ 2 / (∑ i : Fin (n + 1), h i.val) ≤
      ∑ i : Fin (n + 1), dist (z i.castSucc) (z i.succ) ^ 2 / h i.val := by
  let Z : ℕ → X := fun i => if hi : i < n + 2 then z ⟨i, hi⟩ else z 0
  have hcost := dist_sq_div_sum_le_sum_dist_sq_div Z h (n + 1)
    (fun i hi => hh i (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hcost
  have hz0 : Z 0 = z 0 := by simp [Z]
  have hzn : Z (n + 1) = z (Fin.last (n + 1)) := by
    simp only [Z, dite_eq_left (Nat.lt_succ_self (n + 1))]
    rfl
  have hzi (i : Fin (n + 1)) : Z i.val = z i.castSucc := by
    simp only [Z, dite_eq_left (Nat.lt_trans i.isLt (Nat.lt_succ_self _))]
    rfl
  have hzs (i : Fin (n + 1)) : Z (i.val + 1) = z i.succ := by
    simp only [Z, dite_eq_left (Nat.succ_lt_succ i.isLt)]
    rfl
  simpa only [hz0, hzn, hzi, hzs] using hcost

/-- Choose a time edge once, before every tuple of spatial vertices. The
pointwise bound uses the actual finite kernel product and exactly one width loss. -/
theorem exists_kernelChainProduct_gaussian_bound {X : Type*} [PseudoMetricSpace X]
    (n : ℕ) (h : ℕ → ℝ) (hh : ∀ i ≤ n, 0 < h i)
    {α c : ℝ} (hα : 0 ≤ α) (hc : 0 < c) :
    ∃ j ≤ n, ∀ x y : X, ∀ v : Fin n → X,
      kernelChainProduct (fun i x y => ENNReal.ofReal (metricGaussian α c (h i) x y))
        n x y v ≤
      ENNReal.ofReal ((n + 1 : ℝ) ^ α *
        metricGaussian α (2 * c) (∑ i : Fin (n + 1), h i.val) x y) *
      kernelChainProduct
        (Function.update (fun i x y => ENNReal.ofReal (metricGaussian α (2 * c) (h i) x y))
          j (fun _ _ => 1)) n x y v := by
  obtain ⟨j, hj, hmax⟩ := exists_max_image (univ : Finset (Fin (n + 1)))
    (fun i => h i.val) univ_nonempty
  refine ⟨j.val, Nat.le_of_lt_succ j.isLt, fun x y v => ?_⟩
  let z : Fin (n + 2) → X := Fin.cons x (Fin.snoc v y)
  have hcst := finite_chain_cost n z h hh
  have hz0 : z 0 = x := Fin.cons_zero _ _
  have hzn : z (Fin.last (n + 1)) = y := by
    change (Fin.cons x (Fin.snoc v y) : Fin (n + 2) → X) (Fin.last (n + 1)) = y
    rw [Fin.cons_last, Fin.snoc_last]
  rw [hz0, hzn] at hcst
  have hb := gaussian_product_erase_bound univ
    (fun i : Fin (n + 1) => dist (z i.castSucc) (z i.succ)) (fun i => h i.val)
    (dist x y) (fun i _ => hh i.val (Nat.le_of_lt_succ i.isLt)) hj hmax hα hc hcst
  have hn (i : Fin (n + 1)) (width : ℝ) :
      0 ≤ metricGaussian α width (h i.val) (z i.castSucc) (z i.succ) :=
    (metricGaussian_pos α width (hh i.val (Nat.le_of_lt_succ i.isLt)) _ _).le
  rw [kernelChainProduct_update_one]
  change (∏ i : Fin (n + 1), ENNReal.ofReal
    (metricGaussian α c (h i.val) (z i.castSucc) (z i.succ))) ≤ _
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hn i c)]
  have hb' := ENNReal.ofReal_le_ofReal hb
  have hleft : 0 ≤ (n + 1 : ℝ) ^ α * (∑ i : Fin (n + 1), h i.val) ^ (-α) *
      Real.exp (-dist x y ^ 2 / ((2 * c) * (∑ i : Fin (n + 1), h i.val))) := by
    apply mul_nonneg
    · exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (sum_nonneg (fun i _ => (hh i.val
          (Nat.le_of_lt_succ i.isLt)).le)) _)
    · exact (Real.exp_pos _).le
  simp only [card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hb'
  simp only [metricGaussian] at hn
  rw [ENNReal.ofReal_mul hleft, ENNReal.ofReal_prod_of_nonneg
    (fun i _ => hn i (2 * c))] at hb'
  simpa only [metricGaussian, mul_assoc, z] using hb'

/-- The actual finite Gaussian-chain integral has one width loss and n
individual mass factors. The intermediate vertex measures may all differ. -/
theorem lintegral_kernelChainProduct_gaussian_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : ℕ → Measure X) [∀ i, SigmaFinite (μ i)] (n : ℕ) (h : ℕ → ℝ)
    (hh : ∀ i ≤ n, 0 < h i) {α c : ℝ} (hα : 0 ≤ α) (hc : 0 < c)
    (A : ℝ≥0∞)
    (hrow : ∀ i < n, ∀ x, ∫⁻ y, ENNReal.ofReal (metricGaussian α (2 * c) (h i) x y)
      ∂μ (i + 1) ≤ A)
    (hcol : ∀ i, 0 < i → i ≤ n → ∀ y,
      ∫⁻ x, ENNReal.ofReal (metricGaussian α (2 * c) (h i) x y) ∂μ i ≤ A)
    (x y : X) :
    (∫⁻ v : Fin n → X,
      kernelChainProduct (fun i x y => ENNReal.ofReal (metricGaussian α c (h i) x y))
        n x y v ∂Measure.pi (fun i : Fin n => μ (i.val + 1))) ≤
      ENNReal.ofReal ((n + 1 : ℝ) ^ α *
        metricGaussian α (2 * c) (∑ i : Fin (n + 1), h i.val) x y) * A ^ n := by
  obtain ⟨j, hj, hb⟩ := exists_kernelChainProduct_gaussian_bound (X := X) n h hh hα hc
  let F : ℕ → X → X → ℝ≥0∞ := fun i x y =>
    ENNReal.ofReal (metricGaussian α (2 * c) (h i) x y)
  have hF (i : ℕ) : Measurable (Function.uncurry (F i)) :=
    (continuous_metricGaussian α (2 * c) (h i)).measurable.ennreal_ofReal
  have hFu : ∀ i ≤ n, Measurable (Function.uncurry
      (Function.update F j (fun _ _ => 1) i)) := by
    intro i _
    by_cases hij : i = j
    · subst i
      simpa only [Function.update_self, Function.uncurry_def] using
        (measurable_const : Measurable (fun _ : X × X => (1 : ℝ≥0∞)))
    · simpa only [Function.update_of_ne hij] using hF i
  calc
    _ ≤ ∫⁻ v : Fin n → X,
        ENNReal.ofReal ((n + 1 : ℝ) ^ α *
          metricGaussian α (2 * c) (∑ i : Fin (n + 1), h i.val) x y) *
        kernelChainProduct (Function.update F j (fun _ _ => 1)) n x y v
          ∂Measure.pi (fun i : Fin n => μ (i.val + 1)) := lintegral_mono (hb x y)
    _ = _ * ∫⁻ v : Fin n → X,
        kernelChainProduct (Function.update F j (fun _ _ => 1)) n x y v
          ∂Measure.pi (fun i : Fin n => μ (i.val + 1)) :=
      lintegral_const_mul _ (measurable_kernelChainProduct _ n hFu x y)
    _ ≤ _ := mul_le_mul le_rfl (lintegral_kernelChainProduct_update_one_le μ F n
      (fun i _ => hF i) A hrow hcol j hj x y) bot_le bot_le

/-- The real-valued product of the original n+1 distance Gaussians. -/
def metricGaussianChainProduct {X : Type*} [PseudoMetricSpace X]
    (n : ℕ) (h : ℕ → ℝ) (α c : ℝ) (x y : X) (v : Fin n → X) : ℝ :=
  let z : Fin (n + 2) → X := Fin.cons x (Fin.snoc v y)
  ∏ i : Fin (n + 1), metricGaussian α c (h i.val) (z i.castSucc) (z i.succ)

/-- Every actual finite Gaussian product is nonnegative at positive times. -/
theorem metricGaussianChainProduct_nonneg {X : Type*} [PseudoMetricSpace X]
    (n : ℕ) (h : ℕ → ℝ) (hh : ∀ i ≤ n, 0 < h i) (α c : ℝ)
    (x y : X) (v : Fin n → X) : 0 ≤ metricGaussianChainProduct n h α c x y v := by
  exact prod_nonneg (fun i _ => (metricGaussian_pos α c
    (hh i.val (Nat.le_of_lt_succ i.isLt)) _ _).le)

/-- Conversion to extended nonnegative reals preserves the actual finite product. -/
theorem ofReal_metricGaussianChainProduct {X : Type*} [PseudoMetricSpace X]
    (n : ℕ) (h : ℕ → ℝ) (hh : ∀ i ≤ n, 0 < h i) (α c : ℝ)
    (x y : X) (v : Fin n → X) :
    ENNReal.ofReal (metricGaussianChainProduct n h α c x y v) =
      kernelChainProduct (fun i x y => ENNReal.ofReal (metricGaussian α c (h i) x y))
        n x y v := by
  exact ENNReal.ofReal_prod_of_nonneg (fun i _ =>
    (metricGaussian_pos α c (hh i.val (Nat.le_of_lt_succ i.isLt)) _ _).le)

/-- The original finite Gaussian product is continuous in the intermediate vertices. -/
theorem continuous_metricGaussianChainProduct {X : Type*} [PseudoMetricSpace X]
    (n : ℕ) (h : ℕ → ℝ) (α c : ℝ) (x y : X) :
    Continuous (metricGaussianChainProduct n h α c x y) := by
  have hz : Continuous (fun v : Fin n → X =>
      (Fin.cons x (Fin.snoc v y) : Fin (n + 2) → X)) :=
    continuous_const.finCons (A := fun _ : Fin (n + 2) => X)
      (continuous_id.finSnoc (A := fun _ : Fin (n + 1) => X) continuous_const)
  apply continuous_finsetProd
  intro i _
  exact (continuous_metricGaussian α c (h i.val)).comp
    (((continuous_apply i.castSucc).comp hz).prodMk ((continuous_apply i.succ).comp hz))

/-- Jointly continuous factors make the real finite product measurable. -/
theorem measurable_metricGaussianChainProduct {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (n : ℕ) (h : ℕ → ℝ) (α c : ℝ) (x y : X) :
    Measurable (metricGaussianChainProduct n h α c x y) :=
  (continuous_metricGaussianChainProduct n h α c x y).measurable

/-- Finite individual mass bounds prove genuine Bochner integrability of the
Gaussian chain and its one-width-loss estimate over the original product measure. -/
theorem integrable_metricGaussianChainProduct_and_integral_le
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : ℕ → Measure X) [∀ i, SigmaFinite (μ i)]
    (n : ℕ) (h : ℕ → ℝ) (hh : ∀ i ≤ n, 0 < h i)
    {α c A : ℝ} (hα : 0 ≤ α) (hc : 0 < c) (hA : 0 ≤ A)
    (hrow : ∀ i < n, ∀ x, ∫⁻ y, ENNReal.ofReal (metricGaussian α (2 * c) (h i) x y)
      ∂μ (i + 1) ≤ ENNReal.ofReal A)
    (hcol : ∀ i, 0 < i → i ≤ n → ∀ y,
      ∫⁻ x, ENNReal.ofReal (metricGaussian α (2 * c) (h i) x y) ∂μ i ≤ ENNReal.ofReal A)
    (x y : X) :
    Integrable (metricGaussianChainProduct n h α c x y)
      (Measure.pi (fun i : Fin n => μ (i.val + 1))) ∧
    (∫ v : Fin n → X, metricGaussianChainProduct n h α c x y v
      ∂Measure.pi (fun i : Fin n => μ (i.val + 1))) ≤
        A ^ n * (n + 1 : ℝ) ^ α *
          metricGaussian α (2 * c) (∑ i : Fin (n + 1), h i.val) x y := by
  have hsum : 0 < ∑ i : Fin (n + 1), h i.val :=
    sum_pos (fun i _ => hh i.val (Nat.le_of_lt_succ i.isLt)) univ_nonempty
  have hB : 0 ≤ (n + 1 : ℝ) ^ α *
      metricGaussian α (2 * c) (∑ i : Fin (n + 1), h i.val) x y :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (metricGaussian_pos α (2 * c) hsum x y).le
  have hb := lintegral_kernelChainProduct_gaussian_le μ n h hh hα hc
    (ENNReal.ofReal A) hrow hcol x y
  simp_rw [← ofReal_metricGaussianChainProduct n h hh] at hb
  rw [← ENNReal.ofReal_pow hA, ← ENNReal.ofReal_mul hB] at hb
  have hm : AEStronglyMeasurable (metricGaussianChainProduct n h α c x y)
      (Measure.pi (fun i : Fin n => μ (i.val + 1))) :=
    (measurable_metricGaussianChainProduct n h α c x y).aestronglyMeasurable
  have hn : 0 ≤ᵐ[Measure.pi (fun i : Fin n => μ (i.val + 1))]
      metricGaussianChainProduct n h α c x y :=
    Filter.Eventually.of_forall (metricGaussianChainProduct_nonneg n h hh α c x y)
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hm hn).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm]
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (mul_nonneg hB (pow_nonneg hA n))] at hr
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hr

end HeatKernel
