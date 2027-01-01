/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.GaussianChainCost
import Mathlib.Data.Finset.Max

/-!
# A Gaussian chain bound after omitting a largest time increment

One edge chosen from the time increments alone leaves two chains to integrate
from their free ends. The endpoint Gaussian has only one width doubling.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace HeatKernel

private theorem largest_weight_rpow_bound {ι : Type*} (s : Finset ι) (h : ι → ℝ)
    (hh : ∀ i ∈ s, 0 < h i) {j : ι} (hj : j ∈ s) (hmax : ∀ i ∈ s, h i ≤ h j)
    {α : ℝ} (hα : 0 ≤ α) :
    h j ^ (-α) ≤ (s.card : ℝ) ^ α * (∑ i ∈ s, h i) ^ (-α) := by
  have hsum : 0 < ∑ i ∈ s, h i := sum_pos hh ⟨j, hj⟩
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr ⟨j, hj⟩
  have hbound : (∑ i ∈ s, h i) ≤ (s.card : ℝ) * h j := by
    calc
      _ ≤ ∑ _i ∈ s, h j := sum_le_sum hmax
      _ = _ := by simp [nsmul_eq_mul]
  have hratio : (∑ i ∈ s, h i) / (s.card : ℝ) ≤ h j := by
    apply (div_le_iff₀ hcard).mpr
    simpa only [mul_comm] using hbound
  have h := Real.rpow_le_rpow_of_nonpos (div_pos hsum hcard) hratio (neg_nonpos.mpr hα)
  rw [Real.div_rpow hsum.le hcard.le, Real.rpow_neg hcard.le, div_inv_eq_mul] at h
  simpa only [mul_comm] using h

/-- The full scalar Gaussian product is bounded by one endpoint Gaussian
and the doubled-width product with any largest-time factor omitted. -/
theorem gaussian_product_erase_bound {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (d h : ι → ℝ) (D : ℝ)
    (hh : ∀ i ∈ s, 0 < h i) {j : ι} (hj : j ∈ s) (hmax : ∀ i ∈ s, h i ≤ h j)
    {α c : ℝ} (hα : 0 ≤ α) (hc : 0 < c)
    (hcost : D ^ 2 / (∑ i ∈ s, h i) ≤ ∑ i ∈ s, d i ^ 2 / h i) :
    (∏ i ∈ s, h i ^ (-α) * Real.exp (-d i ^ 2 / (c * h i))) ≤
      (s.card : ℝ) ^ α * (∑ i ∈ s, h i) ^ (-α) *
        Real.exp (-D ^ 2 / ((2 * c) * (∑ i ∈ s, h i))) *
          ∏ i ∈ s.erase j, h i ^ (-α) * Real.exp (-d i ^ 2 / ((2 * c) * h i)) := by
  let B := (s.card : ℝ) ^ α * (∑ i ∈ s, h i) ^ (-α)
  let G := fun i => h i ^ (-α) * Real.exp (-d i ^ 2 / ((2 * c) * h i))
  let W := Real.exp (-D ^ 2 / ((2 * c) * (∑ i ∈ s, h i)))
  have hG (i : ι) (hi : i ∈ s) : 0 ≤ G i :=
    mul_nonneg (Real.rpow_nonneg (hh i hi).le _) (Real.exp_pos _).le
  have hjG : G j ≤ B := by
    have he : Real.exp (-d j ^ 2 / ((2 * c) * h j)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _))
        (mul_nonneg (by positivity) (hh j hj).le))
    exact (mul_le_of_le_one_right (Real.rpow_nonneg (hh j hj).le _) he).trans
      (largest_weight_rpow_bound s h hh hj hmax hα)
  have hprod : 0 ≤ ∏ i ∈ s.erase j, G i :=
    prod_nonneg (fun i hi => hG i (mem_of_mem_erase hi))
  calc
    _ = (∏ i ∈ s, h i ^ (-α)) * (∏ i ∈ s, Real.exp (-d i ^ 2 / (c * h i))) :=
      prod_mul_distrib
    _ ≤ (∏ i ∈ s, h i ^ (-α)) *
        (W * ∏ i ∈ s, Real.exp (-d i ^ 2 / ((2 * c) * h i))) :=
      mul_le_mul_of_nonneg_left (gaussian_product_split s d h D hc hcost)
        (prod_nonneg (fun i hi => Real.rpow_nonneg (hh i hi).le _))
    _ = W * ∏ i ∈ s, G i := by rw [prod_mul_distrib]; ring
    _ = W * (G j * ∏ i ∈ s.erase j, G i) := by rw [mul_prod_erase s G hj]
    _ ≤ W * (B * ∏ i ∈ s.erase j, G i) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hjG hprod) (Real.exp_pos _).le
    _ = _ := by dsimp only [B, G, W]; ring

/-- A largest increment is chosen before the spatial vertices. Omitting that
edge leaves a uniform pointwise estimate suitable for finite-chain integration. -/
theorem exists_metric_gaussian_chain_omitted_edge {X : Type*} [PseudoMetricSpace X]
    (h : ℕ → ℝ) {k : ℕ} (hk : 0 < k) (hh : ∀ i ∈ range k, 0 < h i)
    {α c : ℝ} (hα : 0 ≤ α) (hc : 0 < c) :
    ∃ j < k, ∀ z : ℕ → X,
      (∏ i ∈ range k, h i ^ (-α) * Real.exp (-dist (z i) (z (i + 1)) ^ 2 / (c * h i))) ≤
        (k : ℝ) ^ α * (∑ i ∈ range k, h i) ^ (-α) *
          Real.exp (-dist (z 0) (z k) ^ 2 / ((2 * c) * (∑ i ∈ range k, h i))) *
            ∏ i ∈ (range k).erase j,
              h i ^ (-α) * Real.exp (-dist (z i) (z (i + 1)) ^ 2 / ((2 * c) * h i)) := by
  obtain ⟨j, hj, hmax⟩ := exists_max_image (range k) h (nonempty_range_iff.mpr (Nat.ne_of_gt hk))
  refine ⟨j, mem_range.mp hj, fun z => ?_⟩
  simpa only [card_range] using gaussian_product_erase_bound (range k)
    (fun i => dist (z i) (z (i + 1))) h (dist (z 0) (z k)) hh hj hmax hα hc
      (dist_sq_div_sum_le_sum_dist_sq_div z h k hh)

end HeatKernel
