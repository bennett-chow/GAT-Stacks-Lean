import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Differentiating the image of the Euler vector field uses
the actual symmetric second derivative. -/
noncomputable section
open scoped ContDiff

/-- The derivative of the image of the Euler field under a C² map. -/
theorem ContDiffAt.hasFDerivAt_fderiv_apply_self
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) :
    HasFDerivAt (fun y => fderiv ℝ f y y)
      (fderiv ℝ f x + fderiv ℝ (fderiv ℝ f) x x) x := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h := hD.hasFDerivAt.clm_apply (hasFDerivAt_id x)
  apply h.congr_fderiv
  rw [ContinuousLinearMap.comp_id]
  congr 1
  ext w
  exact (hf.isSymmSndFDerivAt (by simp)).eq w x
