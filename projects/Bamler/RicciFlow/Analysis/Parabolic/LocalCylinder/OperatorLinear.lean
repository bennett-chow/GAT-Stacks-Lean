/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.OperatorCalculus
import RicciFlow.Analysis.Calculus.SecondDerivativeLinear

/-! # Linear and time-weighted identities for the actual coordinate operator -/
set_option autoImplicit false
noncomputable section
open Set
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Analysis.Calculus
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- The actual coordinate operator preserves addition on its natural local
spatial and within-time differentiability domain. -/
theorem cylinderOperator_add
    (a b : ℝ) (e : ι → E) (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E)
    (u v : ℝ → E → ℝ) (t : ℝ) (x : E)
    (hut : DifferentiableWithinAt ℝ (fun s => u s x) (Icc a b) t)
    (hvt : DifferentiableWithinAt ℝ (fun s => v s x) (Icc a b) t)
    (hu : ContDiffAt ℝ 2 (u t) x) (hv : ContDiffAt ℝ 2 (v t) x) :
    cylinderOperator a b e A drift (fun s y => u s y + v s y) t x =
      cylinderOperator a b e A drift u t x + cylinderOperator a b e A drift v t x := by
  unfold cylinderOperator
  rw [derivWithin_fun_add hut hvt,
    fderiv_fun_add (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num))]
  simp only [fderiv_fderiv_add_apply hu hv, _root_.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- The actual coordinate operator commutes with finite sums of regular inputs. -/
theorem cylinderOperator_sum {κ : Type*} [Fintype κ]
    (a b : ℝ) (e : ι → E) (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E)
    (u : κ → ℝ → E → ℝ) (t : ℝ) (x : E)
    (hut : ∀ k, DifferentiableWithinAt ℝ (fun s => u k s x) (Icc a b) t)
    (hu : ∀ k, ContDiffAt ℝ 2 (u k t) x) :
    cylinderOperator a b e A drift (fun s y => ∑ k, u k s y) t x =
      ∑ k, cylinderOperator a b e A drift (u k) t x := by
  unfold cylinderOperator
  rw [derivWithin_fun_sum (fun k _ => hut k),
    fderiv_fun_sum (fun k _ => (hu k).differentiableAt (by norm_num))]
  simp only [fderiv_fderiv_sum_apply hu, _root_.sum_apply, Finset.mul_sum,
    Finset.sum_sub_distrib]
  congr 2
  calc
    (∑ i, ∑ j, ∑ k, A t x i j * fderiv ℝ (fderiv ℝ (u k t)) x (e i) (e j)) =
        ∑ i, ∑ k, ∑ j, A t x i j * fderiv ℝ (fderiv ℝ (u k t)) x (e i) (e j) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- A function of time alone has no spatial operator terms. -/
theorem cylinderOperator_time_only
    (a b : ℝ) (e : ι → E) (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E)
    (h : ℝ → ℝ) (t : ℝ) (x : E) :
    cylinderOperator a b e A drift (fun s _ => h s) t x = derivWithin h (Icc a b) t := by
  simp [cylinderOperator]

/-- Multiplication by an actual time weight retains its within-time derivative. -/
theorem cylinderOperator_time_mul
    (a b : ℝ) (e : ι → E) (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E)
    (h : ℝ → ℝ) (u : ℝ → E → ℝ) (t : ℝ) (x : E)
    (hht : DifferentiableWithinAt ℝ h (Icc a b) t)
    (hut : DifferentiableWithinAt ℝ (fun s => u s x) (Icc a b) t)
    (hu : ContDiffAt ℝ 2 (u t) x) :
    cylinderOperator a b e A drift (fun s y => h s * u s y) t x =
      h t * cylinderOperator a b e A drift u t x +
        u t x * derivWithin h (Icc a b) t := by
  rw [cylinderOperator_mul a b e A drift (fun s _ => h s) u t x
    hht hut contDiffAt_const hu, cylinderOperator_time_only]
  simp

end RicciFlow.Analysis.Parabolic.LocalCylinder
