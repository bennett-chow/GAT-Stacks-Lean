import Continuation.DiracRadialDensity.EulerDerivative
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Module

/-! The first two jets of the Euler derivative plus a scalar multiple. -/
noncomputable section
open Filter
open scoped Topology ContDiff
variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- At the origin, the Euler derivative plus scalar multiplication acts on the first
jet by the scalar increased by one. -/
theorem ContDiffAt.fderiv_euler_add_smul_zero {f : V → F}
    (hf : ContDiffAt ℝ 2 f 0) (c : ℝ) :
    fderiv ℝ (fun x => fderiv ℝ f x x + c • f x) 0 = (c + 1) • fderiv ℝ f 0 := by
  have hd := (hf.hasFDerivAt_fderiv_apply_self.add
    ((hf.differentiableAt (by norm_num)).hasFDerivAt.const_smul c)).fderiv
  refine hd.trans ?_
  simp only [map_zero, add_zero]
  module

/-- At the origin, the Euler derivative plus scalar multiplication acts on every
mixed second jet by the scalar increased by two. Only a C3 germ is required. -/
theorem ContDiffAt.fderiv_fderiv_euler_add_smul_zero {f : V → F}
    (hf : ContDiffAt ℝ 3 f 0) (c : ℝ) (X Y : V) :
    fderiv ℝ (fun x => fderiv ℝ (fun y => fderiv ℝ f y y + c • f y) x X) 0 Y =
      (c + 2) • fderiv ℝ (fderiv ℝ f) 0 Y X := by
  have hf₂ : ContDiffAt ℝ 2 f 0 := hf.of_le (by norm_num)
  have hdf : ContDiffAt ℝ 2 (fderiv ℝ f) 0 := hf.fderiv_right (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) 0 := hdf.differentiableAt (by norm_num)
  have hdd : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) 0 :=
    (hdf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hnear : (fun x => fderiv ℝ (fun y => fderiv ℝ f y y + c • f y) x X) =ᶠ[𝓝 0]
      fun x => fderiv ℝ f x X + fderiv ℝ (fderiv ℝ f) x x X + c • fderiv ℝ f x X := by
    filter_upwards [hf₂.eventually (by norm_num)] with x hx
    have hg := (hx.hasFDerivAt_fderiv_apply_self.add
      ((hx.differentiableAt (by norm_num)).hasFDerivAt.const_smul c)).fderiv
    exact congrArg (fun T : V →L[ℝ] F => T X) hg
  have hfirst := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) X (0 : V))
  have hsecond := (hdd.hasFDerivAt.clm_apply (hasFDerivAt_id (0 : V))).clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) X (0 : V))
  have htotal := ((hfirst.add hsecond).add (hfirst.const_smul c)).fderiv
  refine (congrArg (fun T : V →L[ℝ] F => T Y) hnear.fderiv_eq).trans
    ((congrArg (fun T : V →L[ℝ] F => T Y) htotal).trans ?_)
  simp only [id_eq, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply, zero_apply, map_zero,
    add_zero, zero_add]
  module
