/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.DirectionalCommutation
import Mathlib.Data.Matrix.Basic

/-! # Actual coefficient commutators for spatial differentiation -/
set_option autoImplicit false
noncomputable section
open Filter
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Analysis.Calculus
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- Differentiating the actual nondivergence second-order term retains the
coefficient-gradient contribution and the Hessian of the directional derivative. -/
theorem fderiv_diffusion_apply {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 3 f x) (e : ι → E) (A : E → Matrix ι ι ℝ)
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x) (v : E) :
    fderiv ℝ (fun y => ∑ i, ∑ j, A y i j * fderiv ℝ (fderiv ℝ f) y (e i) (e j)) x v =
      (∑ i, ∑ j, A x i j *
        fderiv ℝ (fderiv ℝ (fun y => fderiv ℝ f y v)) x (e i) (e j)) +
      ∑ i, ∑ j, fderiv ℝ (fun y => A y i j) x v *
        fderiv ℝ (fderiv ℝ f) x (e i) (e j) := by
  have hh (i j : ι) : DifferentiableAt ℝ
      (fun y => fderiv ℝ (fderiv ℝ f) y (e i) (e j)) x :=
    ((((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  rw [fderiv_fun_sum (fun i _ => DifferentiableAt.fun_sum (fun j _ =>
    (hA i j).fun_mul (hh i j)))]
  simp only [_root_.sum_apply]
  simp_rw [fderiv_fun_sum (fun j _ => (hA _ j).fun_mul (hh _ j)), _root_.sum_apply]
  simp_rw [fderiv_fun_mul (hA _ _) (hh _ _), _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, ← hessian_directional_comm hf]
  simp only [Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Differentiating the actual drift term retains the derivative of the drift,
with the Hessian term identified with the drift of the directional derivative. -/
theorem fderiv_drift_apply {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (B : E → E) (hB : DifferentiableAt ℝ B x) (v : E) :
    fderiv ℝ (fun y => fderiv ℝ f y (B y)) x v =
      fderiv ℝ (fun y => fderiv ℝ f y v) x (B x) +
        fderiv ℝ f x (fderiv ℝ B x v) := by
  rw [fderiv_clm_apply
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)) hB]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [fderiv_directional_apply hf]
  have he := (hf.isSymmSndFDerivAt
    (by norm_num [minSmoothness_of_isRCLikeNormedField])) v (B x)
  rw [he]
  ring

end RicciFlow.Analysis.Parabolic.LocalCylinder
