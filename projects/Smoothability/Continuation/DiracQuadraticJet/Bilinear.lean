import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Second derivatives of bilinear products at a common zero. -/
noncomputable section
open Filter
open scoped Topology ContDiff
namespace ContinuousLinearMap
variable {V E F G : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- At a common zero of the two factors, the second derivative of a bilinear product
only depends on their first derivatives. The two factors and directions may differ. -/
theorem fderiv_fderiv_bilinear_at_zero (B : E →L[ℝ] F →L[ℝ] G)
    {u : V → E} {v : V → F} {x : V}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (huz : u x = 0) (hvz : v x = 0) (X Y : V) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => B (u z) (v z)) y X) x Y =
      B (fderiv ℝ u x X) (fderiv ℝ v x Y) +
        B (fderiv ℝ u x Y) (fderiv ℝ v x X) := by
  have hu₁ : ContDiffAt ℝ 1 u x := hu.of_le (by norm_num)
  have hv₁ : ContDiffAt ℝ 1 v x := hv.of_le (by norm_num)
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdv : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let uX := fun y => fderiv ℝ u y X
  let vX := fun y => fderiv ℝ v y X
  have huX : DifferentiableAt ℝ uX x := hdu.clm_apply (differentiableAt_const X)
  have hvX : DifferentiableAt ℝ vX x := hdv.clm_apply (differentiableAt_const X)
  have hd : (fun y => fderiv ℝ (fun z => B (u z) (v z)) y X) =ᶠ[𝓝 x]
      fun y => B (u y) (vX y) + B (uX y) (v y) := by
    filter_upwards [hu₁.eventually (by norm_num), hv₁.eventually (by norm_num)] with y hy hz
    have h := ((B.hasFDerivAt.comp y (hy.differentiableAt (by norm_num)).hasFDerivAt).clm_apply
      (hz.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    exact congrArg (fun T : V →L[ℝ] G => T X) h
  have hux := hu₁.differentiableAt (by norm_num)
  have hvx := hv₁.differentiableAt (by norm_num)
  have hfirst := (B.hasFDerivAt.comp x hux.hasFDerivAt).clm_apply hvX.hasFDerivAt
  have hsecond := (B.hasFDerivAt.comp x huX.hasFDerivAt).clm_apply hvx.hasFDerivAt
  have hfinal := (hfirst.add hsecond).fderiv
  refine (congrArg (fun T : V →L[ℝ] G => T Y) hd.fderiv_eq).trans
    ((congrArg (fun T : V →L[ℝ] G => T Y) hfinal).trans ?_)
  simp only [add_apply, comp_apply, flip_apply, huz, hvz, map_zero, zero_apply, zero_add,
    Function.comp_def, uX, vX, add_comm]

end ContinuousLinearMap
