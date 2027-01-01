/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.SecondDerivativeProduct

/-! # Linear operations on actual scalar Hessians -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace RicciFlow.Analysis.Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual Hessian preserves sums of two locally C2 scalar functions. -/
theorem fderiv_fderiv_add_apply {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => f y + g y)) x v w =
      fderiv ℝ (fderiv ℝ f) x v w + fderiv ℝ (fderiv ℝ g) x v w := by
  have heq : (fun y => fderiv ℝ (fun z => f z + g z) y) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ f y + fderiv ℝ g y) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hyf hyg
    exact fderiv_fun_add (hyf.differentiableAt (by norm_num))
      (hyg.differentiableAt (by norm_num))
  rw [heq.fderiv_eq, fderiv_fun_add
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))]
  simp only [_root_.add_apply]

/-- The actual Hessian commutes with a finite sum of locally C2 functions. -/
theorem fderiv_fderiv_sum_apply {κ : Type*} [Fintype κ] {f : κ → E → ℝ} {x : E}
    (hf : ∀ k, ContDiffAt ℝ 2 (f k) x) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => ∑ k, f k y)) x v w =
      ∑ k, fderiv ℝ (fderiv ℝ (f k)) x v w := by
  have heq : (fun y => fderiv ℝ (fun z => ∑ k, f k z) y) =ᶠ[𝓝 x]
      (fun y => ∑ k, fderiv ℝ (f k) y) := by
    have hall : ∀ᶠ y in 𝓝 x, ∀ k, ContDiffAt ℝ 2 (f k) y :=
      (Filter.eventually_all.mpr (fun k => (hf k).eventually (by norm_num)))
    filter_upwards [hall] with y hy
    exact fderiv_fun_sum fun k _ => (hy k).differentiableAt (by norm_num)
  rw [heq.fderiv_eq, fderiv_fun_sum (fun k _ =>
    (((hf k).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)))]
  simp only [_root_.sum_apply]

end RicciFlow.Analysis.Calculus
