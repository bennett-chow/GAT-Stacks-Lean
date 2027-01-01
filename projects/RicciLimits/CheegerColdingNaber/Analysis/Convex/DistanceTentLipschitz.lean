/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Convex.FiniteApproximation
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Quantitative regularity of canonical distance-tent averages. -/
noncomputable section
open Set Metric
namespace Metric

/-- A canonical distance-tent average preserves the bound on its coefficients. -/
theorem abs_centerMass_distance_tent_le
    {X ι : Type*} [PseudoMetricSpace X] (s : Finset ι) (c : ι → X)
    {r B : ℝ} (hr : 0 < r) (x : X) (hcover : ∃ i ∈ s, dist x (c i) ≤ r)
    {v : ι → ℝ} (hv : ∀ i ∈ s, |v i| ≤ B) :
    |s.centerMass (fun i => max 0 (2 * r - dist x (c i))) v| ≤ B := by
  let w := fun i => max 0 (2 * r - dist x (c i))
  let W := ∑ i ∈ s, w i
  have hw (i : ι) : 0 ≤ w i := le_max_left _ _
  have hW : 0 < W := hr.trans_le (le_sum_distance_tent_of_exists_dist_le s c x hcover)
  change |W⁻¹ * ∑ i ∈ s, w i * v i| ≤ B
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hW.le)]
  calc
    _ ≤ W⁻¹ * ∑ i ∈ s, |w i * v i| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hW.le)
    _ ≤ W⁻¹ * ∑ i ∈ s, w i * B := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hW.le)
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (hv i hi) (hw i)
    _ = B := by rw [← Finset.sum_mul]; exact inv_mul_cancel_left₀ hW.ne' B

/-- Bounded coefficients give an explicit Lipschitz constant for the actual
finite distance-tent average on a covered set. -/
theorem dist_centerMass_distance_tent_le
    {X ι : Type*} [PseudoMetricSpace X] (s : Finset ι) (c : ι → X)
    {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B) {K : Set X}
    (hcover : ∀ x ∈ K, ∃ i ∈ s, dist x (c i) ≤ r)
    {v : ι → ℝ} (hv : ∀ i ∈ s, |v i| ≤ B) {x y : X} (hx : x ∈ K) (hy : y ∈ K) :
    dist (s.centerMass (fun i => max 0 (2 * r - dist x (c i))) v)
      (s.centerMass (fun i => max 0 (2 * r - dist y (c i))) v) ≤
      (2 * (s.card : ℝ) * B / r) * dist x y := by
  let w := fun z i => max 0 (2 * r - dist z (c i))
  let W := fun z => ∑ i ∈ s, w z i
  let N := fun z => ∑ i ∈ s, w z i * v i
  let a := fun z => (W z)⁻¹ * N z
  have hWx : r ≤ W x := le_sum_distance_tent_of_exists_dist_le s c x (hcover x hx)
  have hWy : r ≤ W y := le_sum_distance_tent_of_exists_dist_le s c y (hcover y hy)
  have hWx0 := hr.trans_le hWx
  have hWy0 := hr.trans_le hWy
  have hay : |a y| ≤ B := abs_centerMass_distance_tent_le s c hr y (hcover y hy) hv
  have hwd (i : ι) : |w x i - w y i| ≤ dist x y := by
    have h := abs_max_sub_max_le_abs (2 * r - dist x (c i)) (2 * r - dist y (c i)) 0
    have heq : |(2 * r - dist x (c i)) - (2 * r - dist y (c i))| =
        |dist x (c i) - dist y (c i)| := by
      rw [show (2 * r - dist x (c i)) - (2 * r - dist y (c i)) =
        -(dist x (c i) - dist y (c i)) by ring, abs_neg]
    have hh : |w x i - w y i| ≤ |dist x (c i) - dist y (c i)| := by
      simpa only [w, max_comm, heq] using h
    exact hh.trans (abs_dist_sub_le x y (c i))
  have hWd : |W x - W y| ≤ (s.card : ℝ) * dist x y := by
    change |(∑ i ∈ s, w x i) - ∑ i ∈ s, w y i| ≤ _
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact (Finset.sum_le_sum fun i _ => hwd i).trans_eq (by simp)
  have hNd : |N x - N y| ≤ (s.card : ℝ) * B * dist x y := by
    change |(∑ i ∈ s, w x i * v i) - ∑ i ∈ s, w y i * v i| ≤ _
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ = ∑ i ∈ s, |w x i - w y i| * |v i| := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← sub_mul, abs_mul]
      _ ≤ ∑ _i ∈ s, dist x y * B :=
        Finset.sum_le_sum fun i hi => mul_le_mul (hwd i) (hv i hi) (abs_nonneg _) dist_nonneg
      _ = _ := by simp; ring
  have hid : W x * (a x - a y) = (N x - N y) - a y * (W x - W y) := by
    have hax : W x * a x = N x := by dsimp [a]; rw [← mul_assoc, mul_inv_cancel₀ hWx0.ne', one_mul]
    have hay' : W y * a y = N y := by dsimp [a]; rw [← mul_assoc, mul_inv_cancel₀ hWy0.ne', one_mul]
    nlinarith
  have hscaled : r * |a x - a y| ≤ 2 * (s.card : ℝ) * B * dist x y := by
    calc
      _ ≤ W x * |a x - a y| := mul_le_mul_of_nonneg_right hWx (abs_nonneg _)
      _ = |W x * (a x - a y)| := by rw [abs_mul, abs_of_nonneg hWx0.le]
      _ = |(N x - N y) - a y * (W x - W y)| := congrArg abs hid
      _ ≤ |N x - N y| + |a y * (W x - W y)| := abs_sub _ _
      _ = |N x - N y| + |a y| * |W x - W y| := by rw [abs_mul]
      _ ≤ (s.card : ℝ) * B * dist x y + B * ((s.card : ℝ) * dist x y) :=
        add_le_add hNd (mul_le_mul hay hWd (abs_nonneg _) hB)
      _ = _ := by ring
  change |a x - a y| ≤ _
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hr).mpr
  simpa only [mul_comm r] using hscaled
end Metric
