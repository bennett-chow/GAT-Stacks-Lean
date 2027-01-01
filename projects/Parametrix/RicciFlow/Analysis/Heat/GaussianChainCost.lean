/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Endpoint cost for a finite Gaussian chain

Weighted Cauchy--Schwarz and the metric triangle inequality reserve half
of a whole chain's exponent for its endpoints. The width loss is independent
of the number of edges, including a single edge.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace HeatKernel
variable {X : Type*} [PseudoMetricSpace X]

/-- The squared endpoint distance divided by total time is bounded by the
sum of the squared edge distances divided by their positive time increments. -/
theorem dist_sq_div_sum_le_sum_dist_sq_div (z : ℕ → X) (h : ℕ → ℝ) (k : ℕ)
    (hh : ∀ i ∈ range k, 0 < h i) :
    dist (z 0) (z k) ^ 2 / (∑ i ∈ range k, h i) ≤
      ∑ i ∈ range k, dist (z i) (z (i + 1)) ^ 2 / h i := by
  have ht := dist_le_range_sum_dist z k
  have hs : 0 ≤ ∑ i ∈ range k, dist (z i) (z (i + 1)) :=
    sum_nonneg (fun _ _ => dist_nonneg)
  have hsq : dist (z 0) (z k) ^ 2 ≤
      (∑ i ∈ range k, dist (z i) (z (i + 1))) ^ 2 :=
    (sq_le_sq₀ dist_nonneg hs).mpr ht
  exact (div_le_div_of_nonneg_right hsq (sum_nonneg (fun i hi => (hh i hi).le))).trans
    (sq_sum_div_le_sum_sq_div (range k) (fun i => dist (z i) (z (i + 1))) hh)

/-- A finite scalar Gaussian product reserves one half of its exponent for
any endpoint cost bounded by the weighted sum of its edge costs. -/
theorem gaussian_product_split {ι : Type*} (s : Finset ι)
    (d h : ι → ℝ) (D : ℝ) {c : ℝ} (hc : 0 < c)
    (hcost : D ^ 2 / (∑ i ∈ s, h i) ≤ ∑ i ∈ s, d i ^ 2 / h i) :
    (∏ i ∈ s, Real.exp (-d i ^ 2 / (c * h i))) ≤
      Real.exp (-D ^ 2 / ((2 * c) * (∑ i ∈ s, h i))) *
        ∏ i ∈ s, Real.exp (-d i ^ 2 / ((2 * c) * h i)) := by
  rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hcostdiv := div_le_div_of_nonneg_right hcost (show 0 ≤ 2 * c by positivity)
  have hsum : (∑ i ∈ s, -d i ^ 2 / (c * h i)) =
      -(∑ i ∈ s, d i ^ 2 / h i) / c := by
    calc
      _ = ∑ i ∈ s, (-(d i ^ 2 / h i)) * c⁻¹ := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = (∑ i ∈ s, -(d i ^ 2 / h i)) * c⁻¹ := (Finset.sum_mul _ _ _).symm
      _ = _ := by rw [Finset.sum_neg_distrib, div_eq_mul_inv]
  have hhalf : (∑ i ∈ s, -d i ^ 2 / ((2 * c) * h i)) =
      -(∑ i ∈ s, d i ^ 2 / h i) / (2 * c) := by
    calc
      _ = ∑ i ∈ s, (-(d i ^ 2 / h i)) * (2 * c)⁻¹ := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = (∑ i ∈ s, -(d i ^ 2 / h i)) * (2 * c)⁻¹ := (Finset.sum_mul _ _ _).symm
      _ = _ := by rw [Finset.sum_neg_distrib, div_eq_mul_inv]
  rw [hsum, hhalf]
  have hD : -D ^ 2 / ((2 * c) * (∑ i ∈ s, h i)) =
      -(D ^ 2 / (∑ i ∈ s, h i)) / (2 * c) := by ring
  rw [hD]
  have heq : -(∑ i ∈ s, d i ^ 2 / h i) / c =
      2 * (-(∑ i ∈ s, d i ^ 2 / h i) / (2 * c)) := by ring
  rw [heq]
  simp only [neg_div] at *
  linarith

/-- The whole metric chain loses Gaussian width only once, independently
of its length. Positive increments also cover the one-edge case. -/
theorem metric_gaussian_chain_split (z : ℕ → X) (h : ℕ → ℝ) (k : ℕ)
    (hh : ∀ i ∈ range k, 0 < h i) {c : ℝ} (hc : 0 < c) :
    (∏ i ∈ range k, Real.exp (-dist (z i) (z (i + 1)) ^ 2 / (c * h i))) ≤
      Real.exp (-dist (z 0) (z k) ^ 2 / ((2 * c) * (∑ i ∈ range k, h i))) *
        ∏ i ∈ range k, Real.exp (-dist (z i) (z (i + 1)) ^ 2 / ((2 * c) * h i)) :=
  gaussian_product_split (range k) (fun i => dist (z i) (z (i + 1))) h
    (dist (z 0) (z k)) hc (dist_sq_div_sum_le_sum_dist_sq_div z h k hh)

end HeatKernel
