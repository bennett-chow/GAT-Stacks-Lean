/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.PrincipalFrame

/-! # Scalar and Lipschitz bounds for the principal part in Euclidean coordinates -/

noncomputable section
open Set Metric
open scoped NNReal
namespace DifferentialGeometry.HarmonicRadius
variable {n : ℕ} {I : Type*} [Fintype I]
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem abs_standardPrincipal_le (b : I → E) (a : I → I → E → ℝ) {x : E} {B : ℝ}
    (ha : ∀ i j, |a i j x| ≤ B) (p q : Fin n) :
    |standardPrincipal b a p q x| ≤ ((∑ i, ‖b i‖) ^ 2) * B := by
  calc
    _ ≤ ∑ i, ∑ j, ‖b i‖ * B * ‖b j‖ := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (PiLp.norm_apply_le (b i) p) (ha i j)
        (abs_nonneg _) (norm_nonneg _)) (PiLp.norm_apply_le (b j) q) (abs_nonneg _)
        (mul_nonneg (norm_nonneg _) ((abs_nonneg _).trans (ha i j)))
    _ = _ := by
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem lipschitzOnWith_standardPrincipal (b : I → E) (a : I → I → E → ℝ) {U : Set E}
    {Λ : ℝ≥0} (ha : ∀ i j, LipschitzOnWith Λ (a i j) U) (p q : Fin n) :
    LipschitzOnWith ((∑ i, ‖b i‖₊) ^ 2 * Λ) (standardPrincipal b a p q) U := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  let A i j (_ : E) := a i j x - a i j y
  have h (i j) : |A i j x| ≤ Λ * dist x y := (ha i j).dist_le_mul x hx y hy
  have hh := abs_standardPrincipal_le b A (x := x) h p q
  rw [Real.dist_eq]
  change |(∑ i, ∑ j, _) - (∑ i, ∑ j, _)| ≤ _
  simp only [← Finset.sum_sub_distrib, ← sub_mul, ← mul_sub]
  simpa only [standardPrincipal, A, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_sum,
    coe_nnnorm, mul_assoc] using hh

theorem posDef_of_coercivity {A : Matrix I I ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ i j, A i j = A j i)
    (h : ∀ d : I → ℝ, ∑ i, d i ^ 2 ≤ B * ∑ i, ∑ j, A i j * d i * d j) : A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    exact hs j i
  · intro d hd
    have hne : ∃ i, d i ≠ 0 := by
      by_contra! hall
      exact hd (funext hall)
    have hp : 0 < ∑ i, d i ^ 2 := Finset.sum_pos' (fun i _ => sq_nonneg _)
      (hne.imp fun i hi => ⟨Finset.mem_univ i, sq_pos_of_ne_zero hi⟩)
    have hh := pos_of_mul_pos_right (hp.trans_le (h d)) hB
    convert hh using 1
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end DifferentialGeometry.HarmonicRadius
