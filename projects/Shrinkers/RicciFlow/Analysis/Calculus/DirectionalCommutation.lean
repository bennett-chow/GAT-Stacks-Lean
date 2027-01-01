/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.SecondDerivativeProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Commuting actual constant spatial derivatives -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace RicciFlow.Analysis.Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual fixed-direction derivatives commute under local C2 regularity. -/
theorem fderiv_directional_comm {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    fderiv ℝ (fun y => fderiv ℝ f y w) x v =
      fderiv ℝ (fun y => fderiv ℝ f y v) x w := by
  rw [fderiv_directional_apply hf, fderiv_directional_apply hf]
  exact (hf.isSymmSndFDerivAt (by norm_num [minSmoothness_of_isRCLikeNormedField])) v w

/-- Differentiating the actual Hessian in a fixed direction equals the actual
Hessian of that directional derivative. Three spatial derivatives suffice. -/
theorem hessian_directional_comm {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 3 f x) (v i j : E) :
    fderiv ℝ (fderiv ℝ (fun y => fderiv ℝ f y v)) x i j =
      fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) y i j) x v := by
  have hd (w : E) : ContDiffAt ℝ 2 (fun y => fderiv ℝ f y w) x :=
    (hf.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  rw [← fderiv_directional_apply (hd v) i j]
  have hi : (fun y => fderiv ℝ (fun z => fderiv ℝ f z v) y j) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ (fun z => fderiv ℝ f z j) y v) := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    exact fderiv_directional_comm (hy.of_le (by norm_num)) j v
  rw [hi.fderiv_eq, fderiv_directional_comm (hd j) i v]
  have hj : (fun y => fderiv ℝ (fun z => fderiv ℝ f z j) y i) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ (fderiv ℝ f) y i j) := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    exact fderiv_directional_apply (hy.of_le (by norm_num)) i j
  rw [hj.fderiv_eq]

end RicciFlow.Analysis.Calculus
