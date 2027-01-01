/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.MaximumPrinciple
import RicciFlow.Analysis.Calculus.SecondDerivativeProduct

/-! # Product identities for the actual coordinate parabolic operator -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Analysis.Calculus
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- The product rule for the actual coordinate parabolic operator, with both
ordered coefficient contractions. Time derivatives remain within the given slab. -/
theorem cylinderOperator_mul
    (a b : ℝ) (e : ι → E) (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E)
    (u v : ℝ → E → ℝ) (t : ℝ) (x : E)
    (hut : DifferentiableWithinAt ℝ (fun s => u s x) (Icc a b) t)
    (hvt : DifferentiableWithinAt ℝ (fun s => v s x) (Icc a b) t)
    (hu : ContDiffAt ℝ 2 (u t) x) (hv : ContDiffAt ℝ 2 (v t) x) :
    cylinderOperator a b e A drift (fun s y => u s y * v s y) t x =
      u t x * cylinderOperator a b e A drift v t x +
      v t x * cylinderOperator a b e A drift u t x -
      ∑ i, ∑ j, A t x i j *
        (fderiv ℝ (u t) x (e i) * fderiv ℝ (v t) x (e j) +
          fderiv ℝ (v t) x (e i) * fderiv ℝ (u t) x (e j)) := by
  unfold cylinderOperator
  rw [derivWithin_fun_mul hut hvt,
    fderiv_fun_mul (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num))]
  simp only [fderiv_fderiv_mul_apply hu hv, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  simp only [mul_add, Finset.sum_add_distrib]
  have huA : (∑ i, ∑ j, A t x i j * (u t x * fderiv ℝ (fderiv ℝ (v t)) x (e i) (e j))) =
      u t x * ∑ i, ∑ j, A t x i j * fderiv ℝ (fderiv ℝ (v t)) x (e i) (e j) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hvA : (∑ i, ∑ j, A t x i j * (v t x * fderiv ℝ (fderiv ℝ (u t)) x (e i) (e j))) =
      v t x * ∑ i, ∑ j, A t x i j * fderiv ℝ (fderiv ℝ (u t)) x (e i) (e j) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [huA, hvA]
  ring

/-- The square identity uses the same actual spatial derivative and matrix,
with the factor two in its coercive term. -/
theorem cylinderOperator_sq
    (a b : ℝ) (e : ι → E) (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E)
    (u : ℝ → E → ℝ) (t : ℝ) (x : E)
    (hut : DifferentiableWithinAt ℝ (fun s => u s x) (Icc a b) t)
    (hu : ContDiffAt ℝ 2 (u t) x) :
    cylinderOperator a b e A drift (fun s y => u s y ^ 2) t x =
      2 * u t x * cylinderOperator a b e A drift u t x -
      2 * ∑ i, ∑ j, A t x i j * fderiv ℝ (u t) x (e i) * fderiv ℝ (u t) x (e j) := by
  simp only [pow_two]
  rw [cylinderOperator_mul a b e A drift u u t x hut hut hu hu]
  simp only [mul_add, Finset.sum_add_distrib, mul_assoc]
  ring

end RicciFlow.Analysis.Parabolic.LocalCylinder
