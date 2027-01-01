/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.WeightedMapPerturbation
import Mathlib.Analysis.Calculus.MeanValue


/-! # A finite average under a nonlinear coordinate transition

One first-derivative bound on the closed buffer gives the actual value
 commutator at the endpoint displacement scale. No second derivative is used.
 Source: Chow--Jiang--Naber, Chapter6, weighted_transition_value, V188.
-/

noncomputable section
open scoped BigOperators

namespace WeightedTransition

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The affine part cancels exactly for a subpartition, retaining G(0). -/
private theorem finite_average_transition_remainder_identity
    {ι : Type*} (s : Finset ι) (a : ι → ℝ) (y : ι → E)
    (G : E → F) (A : E →L[ℝ] F) :
    let z := ∑ i ∈ s, a i • y i
    G z - ((1 - ∑ i ∈ s, a i) • G 0 + ∑ i ∈ s, a i • G (y i)) =
      (G z - G 0 - A z) - ∑ i ∈ s, a i • (G (y i) - G 0 - A (y i)) := by
  dsimp only
  simp only [map_sum, map_smul, smul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_smul, sub_smul, one_smul]
  abel

/-- Pointwise affine remainder bounds control the actual nonlinear average.
The transition derivative estimate supplies these bounds on the genuine
convex source window in the intended geometric application. -/
private theorem norm_finite_average_transition_commutator_le
    {ι : Type*} (s : Finset ι) (a : ι → ℝ) (y : ι → E)
    (G : E → F) (A : E →L[ℝ] F) {ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hsum : ∑ i ∈ s, a i ≤ 1)
    (hy : ∀ i ∈ s, ‖G (y i) - G 0 - A (y i)‖ ≤ ε)
    (hz : ‖G (∑ i ∈ s, a i • y i) - G 0 - A (∑ i ∈ s, a i • y i)‖ ≤ ε) :
    ‖G (∑ i ∈ s, a i • y i) -
      ((1 - ∑ i ∈ s, a i) • G 0 + ∑ i ∈ s, a i • G (y i))‖ ≤ 2 * ε := by
  rw [finite_average_transition_remainder_identity s a y G A]
  have hb : ‖∑ i ∈ s, a i • (G (y i) - G 0 - A (y i))‖ ≤ ε := by
    calc
      _ ≤ ∑ i ∈ s, ‖a i • (G (y i) - G 0 - A (y i))‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s, a i * ε := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha i hi)]
        exact mul_le_mul_of_nonneg_left (hy i hi) (ha i hi)
      _ = (∑ i ∈ s, a i) * ε := (Finset.sum_mul ..).symm
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hsum hε
      _ = ε := one_mul _
  exact (norm_sub_le _ _).trans ((add_le_add hz hb).trans_eq (by ring))

/-- A first-derivative transition bound on the actual closed buffer gives
an error at the physical endpoint scale, without a second derivative. -/
theorem norm_finite_average_transition_commutator_le_of_fderiv
    {ι : Type*} (s : Finset ι) (a : ι → ℝ) (y : ι → E)
    (G : E → F) (A : E →L[ℝ] F) {η ell R : ℝ}
    (hη : 0 ≤ η) (hell : 0 ≤ ell) (hellR : ell ≤ R)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hsum : ∑ i ∈ s, a i ≤ 1)
    (hy : ∀ i ∈ s, ‖y i‖ ≤ ell)
    (hdiff : ∀ z ∈ Metric.closedBall (0 : E) R, DifferentiableAt ℝ G z)
    (hD : ∀ z ∈ Metric.closedBall (0 : E) R, ‖fderiv ℝ G z - A‖ ≤ η) :
    ‖G (∑ i ∈ s, a i • y i) -
      ((1 - ∑ i ∈ s, a i) • G 0 + ∑ i ∈ s, a i • G (y i))‖ ≤ 2 * η * ell := by
  have hz : ‖∑ i ∈ s, a i • y i‖ ≤ ell := by
    calc
      _ ≤ ∑ i ∈ s, ‖a i • y i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s, a i * ell := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha i hi)]
        exact mul_le_mul_of_nonneg_left (hy i hi) (ha i hi)
      _ = (∑ i ∈ s, a i) * ell := (Finset.sum_mul ..).symm
      _ ≤ 1 * ell := mul_le_mul_of_nonneg_right hsum hell
      _ = ell := one_mul _
  have hrem (z : E) (hn : ‖z‖ ≤ ell) : ‖G z - G 0 - A z‖ ≤ η * ell := by
    have hzero : (0 : E) ∈ Metric.closedBall (0 : E) R := by
      simpa only [Metric.mem_closedBall, dist_self] using hell.trans hellR
    have hmem : z ∈ Metric.closedBall (0 : E) R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hn.trans hellR
    have hm := (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le'
      hdiff hD hzero hmem
    simp only [sub_zero] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hn hη)
  have h := norm_finite_average_transition_commutator_le s a y G A
    (mul_nonneg hη hell) ha hsum (fun i hi => hrem (y i) (hy i hi))
    (hrem _ hz)
  simpa only [mul_assoc] using h

end WeightedTransition
end
