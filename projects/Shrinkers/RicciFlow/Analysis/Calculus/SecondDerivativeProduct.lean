/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Actual second Fréchet derivatives of scalar products -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace RicciFlow.Analysis.Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentiating a fixed directional derivative evaluates the actual
Fréchet Hessian on the same ordered pair of directions. -/
theorem fderiv_directional_apply {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    fderiv ℝ (fun y => fderiv ℝ f y w) x v = fderiv ℝ (fderiv ℝ f) x v w := by
  rw [fderiv_clm_apply
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    (differentiableAt_const w)]
  simp

/-- The full product rule for the actual Fréchet Hessian, with both cross terms
and no symmetry convention hidden in its ordered arguments. -/
theorem fderiv_fderiv_mul_apply {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => f y * g y)) x v w =
      f x * fderiv ℝ (fderiv ℝ g) x v w +
      g x * fderiv ℝ (fderiv ℝ f) x v w +
      fderiv ℝ f x v * fderiv ℝ g x w +
      fderiv ℝ g x v * fderiv ℝ f x w := by
  have hfd := hf.differentiableAt (by norm_num)
  have hgd := hg.differentiableAt (by norm_num)
  have hdf : DifferentiableAt ℝ (fun y => fderiv ℝ f y w) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  have hdg : DifferentiableAt ℝ (fun y => fderiv ℝ g y w) x :=
    ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  have heq : (fun y => fderiv ℝ (fun z => f z * g z) y w) =ᶠ[𝓝 x]
      (fun y => f y * fderiv ℝ g y w + g y * fderiv ℝ f y w) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hyf hyg
    rw [fderiv_fun_mul (hyf.differentiableAt (by norm_num))
      (hyg.differentiableAt (by norm_num))]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  have he := congrArg (fun L : E →L[ℝ] ℝ => L v) heq.fderiv_eq
  rw [fderiv_directional_apply (hf.mul hg) v w] at he
  rw [fderiv_fun_add (hfd.fun_mul hdg) (hgd.fun_mul hdf),
    fderiv_fun_mul hfd hdg, fderiv_fun_mul hgd hdf] at he
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    fderiv_directional_apply hf, fderiv_directional_apply hg] at he
  rw [he]
  ring

end RicciFlow.Analysis.Calculus
