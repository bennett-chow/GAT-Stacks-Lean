/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Calculus.SmoothMaximum
import HarmonicMaps.Analysis.Calculus.SecondDerivativeProduct
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Smooth normalization of a finite cutoff family

The positive normalizer dominates the raw sum. Consequently the normalized
weights form a subpartition everywhere and a partition wherever the raw sum
lies above the transition interval. Supports are exactly preserved.
-/
open Set ContinuousLinearMap
open scoped NNReal
noncomputable section
variable {E ι : Type*}

/-- Normalize a finite family using a fixed positive smooth upper maximum. -/
def smoothNormalize (s : Finset ι) (f : ι → E → ℝ) (ε a : ℝ) (i : ι) (x : E) : ℝ :=
  f i x / Real.smoothMaxConst ε a (∑ j ∈ s, f j x)

theorem smoothNormalize_nonneg (s : Finset ι) (f : ι → E → ℝ)
    {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) {i : ι} {x : E} (hi : 0 ≤ f i x) :
    0 ≤ smoothNormalize s f ε a i x :=
  div_nonneg hi (Real.smoothMaxConst_pos hε ha).le

/-- Finite normalization preserves the individual supports exactly. -/
theorem support_smoothNormalize (s : Finset ι) (f : ι → E → ℝ)
    {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) (i : ι) :
    Function.support (smoothNormalize s f ε a i) = Function.support (f i) := by
  ext x
  simp only [Function.mem_support, smoothNormalize, ne_eq, div_eq_zero_iff,
    (Real.smoothMaxConst_pos hε ha).ne', or_false]

/-- A nonnegative raw family gives total absolute weight at most one. -/
theorem sum_abs_smoothNormalize_le_one (s : Finset ι) (f : ι → E → ℝ)
    {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) (x : E) (hf : ∀ i ∈ s, 0 ≤ f i x) :
    ∑ i ∈ s, |smoothNormalize s f ε a i x| ≤ 1 := by
  rw [Finset.sum_congr rfl (fun i hi =>
    abs_of_nonneg (smoothNormalize_nonneg s f hε ha (hf i hi)))]
  change (∑ i ∈ s, f i x / Real.smoothMaxConst ε a (∑ j ∈ s, f j x)) ≤ 1
  rw [← Finset.sum_div]
  exact (div_le_one (Real.smoothMaxConst_pos hε ha)).mpr (Real.le_smoothMaxConst_right hε)

/-- On the covered region the finite normalized family sums exactly to one. -/
theorem sum_smoothNormalize_eq_one (s : Finset ι) (f : ι → E → ℝ)
    {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) {x : E} (hx : a + ε ≤ ∑ i ∈ s, f i x) :
    ∑ i ∈ s, smoothNormalize s f ε a i x = 1 := by
  simp only [smoothNormalize, Real.smoothMaxConst_eq_right hε hx]
  rw [← Finset.sum_div, div_self (ne_of_gt (lt_of_lt_of_le (by positivity : 0 < a + ε) hx))]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- No division singularity is introduced by the normalization. -/
theorem contDiff_smoothNormalize {n : ℕ∞} (s : Finset ι) (f : ι → E → ℝ)
    {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) (hf : ∀ i ∈ s, ContDiff ℝ n (f i))
    {i : ι} (hi : i ∈ s) : ContDiff ℝ n (smoothNormalize s f ε a i) := by
  have hs : ContDiff ℝ n (fun x => ∑ j ∈ s, f j x) := ContDiff.sum hf
  exact (hf i hi).div (((Real.contDiff_smoothMaxConst ε a).of_le (mod_cast le_top)).comp hs)
    (fun _ => (Real.smoothMaxConst_pos hε ha).ne')

private theorem cutoff_jet_budgets (s : Finset ι) (f : ι → E → ℝ) (h : ℝ → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ 2 (f i)) (hh : ContDiff ℝ 2 h)
    (x : E) (hnonneg : ∀ i ∈ s, 0 ≤ f i x) :
    let S : E → ℝ := fun y => ∑ i ∈ s, f i y
    let D := ∑ i ∈ s, ‖fderiv ℝ (f i) x‖
    let H := ∑ i ∈ s, ‖fderiv ℝ (fderiv ℝ (f i)) x‖
    (∑ i ∈ s, ‖fderiv ℝ (fun y => h (S y) * f i y) x‖) ≤
      (|h (S x)| + S x * ‖fderiv ℝ h (S x)‖) * D ∧
    (∑ i ∈ s, ‖fderiv ℝ (fderiv ℝ (fun y => h (S y) * f i y)) x‖) ≤
      (|h (S x)| + S x * ‖fderiv ℝ h (S x)‖) * H +
        (2 * ‖fderiv ℝ h (S x)‖ + S x * ‖fderiv ℝ (fderiv ℝ h) (S x)‖) * D ^ 2 := by
  let S : E → ℝ := fun y => ∑ i ∈ s, f i y
  let D := ∑ i ∈ s, ‖fderiv ℝ (f i) x‖
  let H := ∑ i ∈ s, ‖fderiv ℝ (fderiv ℝ (f i)) x‖
  have hS : ContDiff ℝ 2 S := ContDiff.sum hf
  have hn : 0 ≤ S x := Finset.sum_nonneg hnonneg
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => norm_nonneg (fderiv ℝ (f i) x)
  have hH : 0 ≤ H := Finset.sum_nonneg fun i _ => norm_nonneg (fderiv ℝ (fderiv ℝ (f i)) x)
  have hS1 : ‖fderiv ℝ S x‖ ≤ D := by
    rw [show S = (fun y => ∑ i ∈ s, f i y) from rfl,
      fderiv_fun_sum (fun i hi => (hf i hi).differentiable (by norm_num) x)]
    exact norm_sum_le s (fun i => fderiv ℝ (f i) x)
  have hS2 : ‖fderiv ℝ (fderiv ℝ S) x‖ ≤ H := norm_fderiv_fderiv_sum_le s f hf x
  have hc1 : ‖fderiv ℝ (h ∘ S) x‖ ≤ ‖fderiv ℝ h (S x)‖ * D := by
    rw [fderiv_comp x (hh.differentiable (by norm_num) _) (hS.differentiable (by norm_num) _)]
    exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hS1 (norm_nonneg _))
  have hc2 : ‖fderiv ℝ (fderiv ℝ (h ∘ S)) x‖ ≤
      ‖fderiv ℝ h (S x)‖ * H + ‖fderiv ℝ (fderiv ℝ h) (S x)‖ * D ^ 2 := by
    apply (hS.contDiffAt.norm_fderiv_fderiv_comp_le hh.contDiffAt).trans
    gcongr
  have hb := sum_norm_fderiv_smul_bounds s f (x := x) ((hh.comp hS).contDiffAt)
    (fun i hi => (hf i hi).contDiffAt)
  have hsval : (∑ i ∈ s, ‖f i x‖) = S x :=
    Finset.sum_congr rfl fun i hi => Real.norm_of_nonneg (hnonneg i hi)
  simp only [smul_eq_mul, Function.comp_apply, hsval] at hb
  constructor
  · apply hb.1.trans
    calc
      _ ≤ |h (S x)| * D + (‖fderiv ℝ h (S x)‖ * D) * S x := by gcongr
      _ = _ := by ring
  · apply hb.2.trans
    calc
      _ ≤ |h (S x)| * H + 2 * (‖fderiv ℝ h (S x)‖ * D) * D +
          (‖fderiv ℝ h (S x)‖ * H + ‖fderiv ℝ (fderiv ℝ h) (S x)‖ * D ^ 2) * S x := by
        gcongr
      _ = _ := by ring

/-- Uniform derivative constants for normalization depend on an upper bound for
the raw sum, not on the number of cutoffs. Raw overlap/derivative bounds can
therefore be supplied separately by a covering argument. -/
theorem exists_smoothNormalize_derivative_constants {ε a N : ℝ}
    (hε : 0 < ε) (ha : 0 < a) (hN : 0 ≤ N) :
    ∃ C₁ C₂ : ℝ≥0, ∀ (s : Finset ι) (f : ι → E → ℝ),
      (∀ i ∈ s, ContDiff ℝ 2 (f i)) → ∀ x,
      (∀ i ∈ s, 0 ≤ f i x) → (∑ i ∈ s, f i x) ≤ N →
      (∑ i ∈ s, ‖fderiv ℝ (smoothNormalize s f ε a i) x‖) ≤
        (C₁ : ℝ) * (∑ i ∈ s, ‖fderiv ℝ (f i) x‖) ∧
      (∑ i ∈ s, ‖fderiv ℝ (fderiv ℝ (smoothNormalize s f ε a i)) x‖) ≤
        (C₁ : ℝ) * (∑ i ∈ s, ‖fderiv ℝ (fderiv ℝ (f i)) x‖) +
        (C₂ : ℝ) * (∑ i ∈ s, ‖fderiv ℝ (f i) x‖) ^ 2 := by
  let h : ℝ → ℝ := fun t => (Real.smoothMaxConst ε a t)⁻¹
  have hh : ContDiff ℝ 2 h :=
    ((Real.contDiff_smoothMaxConst ε a).of_le (by norm_num)).inv
      (fun _ => (Real.smoothMaxConst_pos hε ha).ne')
  have hd1 : Continuous (fderiv ℝ h) :=
    (hh.fderiv_right (m := 1) (by norm_num)).continuous
  have hd2 : Continuous (fderiv ℝ (fderiv ℝ h)) :=
    ((hh.fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuous
  have hn1 : Continuous (fun t => ‖fderiv ℝ h t‖) := hd1.norm
  have hn2 : Continuous (fun t => ‖fderiv ℝ (fderiv ℝ h) t‖) :=
    Continuous.norm (f := fderiv ℝ (fderiv ℝ h)) hd2
  obtain ⟨M₁, hM₁⟩ := ((isCompact_Icc : IsCompact (Icc 0 N)).image hn1).bddAbove
  obtain ⟨M₂, hM₂⟩ := ((isCompact_Icc : IsCompact (Icc 0 N)).image hn2).bddAbove
  let L₁ := max M₁ 0
  let L₂ := max M₂ 0
  have hL₁ : 0 ≤ L₁ := le_max_right _ _
  have hL₂ : 0 ≤ L₂ := le_max_right _ _
  let C₁ : ℝ≥0 := ⟨a⁻¹ + N * L₁, by positivity⟩
  let C₂ : ℝ≥0 := ⟨2 * L₁ + N * L₂, by positivity⟩
  refine ⟨C₁, C₂, ?_⟩
  intro s f hf x hfn hsum
  let S := ∑ i ∈ s, f i x
  have hS : S ∈ Icc 0 N := ⟨Finset.sum_nonneg hfn, hsum⟩
  have h0 : |h S| ≤ a⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr (Real.smoothMaxConst_pos hε ha))]
    exact (inv_le_inv₀ (Real.smoothMaxConst_pos hε ha) ha).mpr
      (Real.le_smoothMaxConst_left hε)
  have h1 : ‖fderiv ℝ h S‖ ≤ L₁ := (hM₁ ⟨S, hS, rfl⟩).trans (le_max_left _ _)
  have h2 : ‖fderiv ℝ (fderiv ℝ h) S‖ ≤ L₂ := (hM₂ ⟨S, hS, rfl⟩).trans (le_max_left _ _)
  have hc1 : |h S| + S * ‖fderiv ℝ h S‖ ≤ (C₁ : ℝ) := by
    exact add_le_add h0 (mul_le_mul hS.2 h1 (norm_nonneg _) hN)
  have hc2 : 2 * ‖fderiv ℝ h S‖ + S * ‖fderiv ℝ (fderiv ℝ h) S‖ ≤ (C₂ : ℝ) := by
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
      (mul_le_mul hS.2 h2 (norm_nonneg (fderiv ℝ (fderiv ℝ h) S)) hN)
  have hb := cutoff_jet_budgets s f h hf hh x hfn
  have he (i : ι) : smoothNormalize s f ε a i =
      fun y => h (∑ j ∈ s, f j y) * f i y := by
    funext y
    simp only [smoothNormalize, h, div_eq_mul_inv, mul_comm]
  simp only [he]
  constructor
  · exact hb.1.trans (mul_le_mul_of_nonneg_right hc1
      (Finset.sum_nonneg fun i _ => norm_nonneg (fderiv ℝ (f i) x)))
  · apply hb.2.trans
    exact add_le_add
      (mul_le_mul_of_nonneg_right hc1
        (Finset.sum_nonneg fun i _ => norm_nonneg (fderiv ℝ (fderiv ℝ (f i)) x)))
      (mul_le_mul_of_nonneg_right hc2 (sq_nonneg _))

end

noncomputable section

open Set ContinuousLinearMap
open scoped NNReal

private theorem smoothMaxConst_lipschitz_one (ε a : ℝ) :
    LipschitzWith 1 (Real.smoothMaxConst ε a) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let c := ε - Real.smoothPositivePart ε ε
  have h := (Real.lipschitzWith_smoothPositivePart ε).norm_sub_le
    (x - a + c) (y - a + c)
  have hsub : (x - a + c) - (y - a + c) = x - y := by ring
  rw [hsub] at h
  rw [Real.dist_eq, Real.dist_eq]
  change |(a + Real.smoothPositivePart ε (x - a + c)) -
      (a + Real.smoothPositivePart ε (y - a + c))| ≤ (1 : ℝ) * |x - y|
  rw [add_sub_add_left_eq_sub]
  simpa only [Real.norm_eq_abs, NNReal.coe_one] using h

private theorem reciprocal_smoothMaxConst_first_coefficient_le
    {ε a t : ℝ} (hε : 0 < ε) (ha : 0 < a) (ht : 0 ≤ t) :
    let h : ℝ → ℝ := fun u => (Real.smoothMaxConst ε a u)⁻¹
    |h t| + t * ‖fderiv ℝ h t‖ ≤ 2 / a := by
  let χ := Real.smoothMaxConst ε a
  let h : ℝ → ℝ := fun u => (χ u)⁻¹
  change |h t| + t * ‖fderiv ℝ h t‖ ≤ 2 / a
  have hχ : 0 < χ t := Real.smoothMaxConst_pos hε ha
  have hχd : DifferentiableAt ℝ χ t :=
    (Real.contDiff_smoothMaxConst ε a).differentiable (by simp) t
  have hχder : |deriv χ t| ≤ 1 := by
    simpa only [Real.norm_eq_abs, NNReal.coe_one] using
      norm_deriv_le_of_lipschitz (smoothMaxConst_lipschitz_one ε a) (x₀ := t)
  have hhd : HasDerivAt h (-deriv χ t / (χ t) ^ 2) t :=
    hχd.hasDerivAt.inv hχ.ne'
  have hDh : ‖fderiv ℝ h t‖ ≤ 1 / (χ t) ^ 2 := by
    rw [← norm_deriv_eq_norm_fderiv, hhd.deriv]
    simp only [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (sq_nonneg (χ t))]
    exact div_le_div_of_nonneg_right hχder (sq_nonneg (χ t))
  have htχ : t ≤ χ t := Real.le_smoothMaxConst_right hε
  have hvalue : |h t| = (χ t)⁻¹ := abs_of_pos (inv_pos.mpr hχ)
  have hinv : (χ t)⁻¹ ≤ a⁻¹ :=
    (inv_le_inv₀ hχ ha).mpr (Real.le_smoothMaxConst_left hε)
  have hterm : t * (1 / (χ t) ^ 2) ≤ (χ t)⁻¹ := by
    calc
      _ ≤ χ t * (1 / (χ t) ^ 2) :=
        mul_le_mul_of_nonneg_right htχ (by positivity)
      _ = (χ t)⁻¹ := by field_simp [hχ.ne']
  calc
    |h t| + t * ‖fderiv ℝ h t‖
        ≤ (χ t)⁻¹ + (χ t)⁻¹ :=
      add_le_add hvalue.le ((mul_le_mul_of_nonneg_left hDh ht).trans hterm)
    _ ≤ a⁻¹ + a⁻¹ := add_le_add hinv hinv
    _ = 2 / a := by ring

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise first-order normalization costs at most `2/a`. This concerns
the literal existing `smoothNormalize`, and requires no neighborhood C2 data
or upper bound on the raw sum. Empty families and zero-dimensional spaces
are allowed. -/
theorem sum_norm_fderiv_smoothNormalize_le
    (s : Finset ι) (f : ι → E → ℝ) {ε a : ℝ}
    (hε : 0 < ε) (ha : 0 < a) {x : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x)
    (hnonneg : ∀ i ∈ s, 0 ≤ f i x) :
    (∑ i ∈ s, ‖fderiv ℝ (smoothNormalize s f ε a i) x‖) ≤
      (2 / a) * (∑ i ∈ s, ‖fderiv ℝ (f i) x‖) := by
  let S : E → ℝ := fun y => ∑ i ∈ s, f i y
  let D : ℝ := ∑ i ∈ s, ‖fderiv ℝ (f i) x‖
  let h : ℝ → ℝ := fun t => (Real.smoothMaxConst ε a t)⁻¹
  have hS : DifferentiableAt ℝ S x := DifferentiableAt.fun_sum hf
  have hS₀ : 0 ≤ S x := Finset.sum_nonneg hnonneg
  have hD₀ : 0 ≤ D := Finset.sum_nonneg fun i _ => norm_nonneg (fderiv ℝ (f i) x)
  have hh : DifferentiableAt ℝ h (S x) :=
    ((Real.contDiff_smoothMaxConst ε a).differentiable (by simp) (S x)).inv
      (Real.smoothMaxConst_pos hε ha).ne'
  have hhS : DifferentiableAt ℝ (h ∘ S) x := hh.comp x hS
  have hDS : ‖fderiv ℝ S x‖ ≤ D := by
    change ‖fderiv ℝ (fun y => ∑ i ∈ s, f i y) x‖ ≤ _
    rw [fderiv_fun_sum hf]
    exact norm_sum_le s (fun i => fderiv ℝ (f i) x)
  have hDhS : ‖fderiv ℝ (h ∘ S) x‖ ≤ ‖fderiv ℝ h (S x)‖ * D := by
    rw [fderiv_comp x hh hS]
    exact (opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hDS (norm_nonneg _))
  have hvalues : (∑ i ∈ s, ‖f i x‖) = S x :=
    Finset.sum_congr rfl fun i hi => Real.norm_of_nonneg (hnonneg i hi)
  have hproducts :
      (∑ i ∈ s, ‖fderiv ℝ (fun y => h (S y) • f i y) x‖) ≤
        |h (S x)| * D + ‖fderiv ℝ (h ∘ S) x‖ * S x := by
    have hp := Finset.sum_le_sum fun i hi =>
      norm_fderiv_smul_le hhS (hf i hi)
    simpa only [Function.comp_apply, Finset.sum_add_distrib,
      ← Finset.mul_sum, hvalues] using hp
  have he (i : ι) : smoothNormalize s f ε a i = fun y => h (S y) • f i y := by
    funext y
    simp only [smoothNormalize, h, S, smul_eq_mul, div_eq_mul_inv, mul_comm]
  simp only [he]
  calc
    (∑ i ∈ s, ‖fderiv ℝ (fun y => h (S y) • f i y) x‖)
        ≤ |h (S x)| * D + ‖fderiv ℝ (h ∘ S) x‖ * S x := hproducts
    _ ≤ |h (S x)| * D + (‖fderiv ℝ h (S x)‖ * D) * S x :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hDhS hS₀)
    _ = (|h (S x)| + S x * ‖fderiv ℝ h (S x)‖) * D := by ring
    _ ≤ (2 / a) * D := mul_le_mul_of_nonneg_right
      (reciprocal_smoothMaxConst_first_coefficient_le hε ha hS₀) hD₀

/-- A genuine raw first-derivative scale budget transfers to the same
normalized family with factor `2/a`. Only nonnegative scale is needed. -/
theorem mul_sum_norm_fderiv_smoothNormalize_le
    (s : Finset ι) (f : ι → E → ℝ) {ε a : ℝ}
    (hε : 0 < ε) (ha : 0 < a) {x : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x)
    (hnonneg : ∀ i ∈ s, 0 ≤ f i x) {r B : ℝ} (hr : 0 ≤ r)
    (hbudget : r * (∑ i ∈ s, ‖fderiv ℝ (f i) x‖) ≤ B) :
    r * (∑ i ∈ s, ‖fderiv ℝ (smoothNormalize s f ε a i) x‖) ≤ (2 / a) * B := by
  calc
    r * (∑ i ∈ s, ‖fderiv ℝ (smoothNormalize s f ε a i) x‖)
        ≤ r * ((2 / a) * (∑ i ∈ s, ‖fderiv ℝ (f i) x‖)) :=
      mul_le_mul_of_nonneg_left (sum_norm_fderiv_smoothNormalize_le s f hε ha hf hnonneg) hr
    _ = (2 / a) * (r * (∑ i ∈ s, ‖fderiv ℝ (f i) x‖)) := by ring
    _ ≤ (2 / a) * B := mul_le_mul_of_nonneg_left hbudget (by positivity)

end
