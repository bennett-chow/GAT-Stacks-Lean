/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.WeylFourierAdjoint

/-! # The spatial cutoff terms in the distributional heat equation -/
noncomputable section
open Set Filter DifferentialGeometry.Tensor.Coordinates
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy
open ParabolicFourier

private theorem real_dir_mul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : V → ℝ} {x : V} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (v : V) : dir v (fun y => f y * g y) x = f x * dir v g x + g x * dir v f x := by
  rw [dir,fderiv_fun_mul hf hg]
  rfl

private theorem real_dir_twice_mul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : V → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x v w : V) :
    fderiv ℝ (fderiv ℝ (fun y => f y * g y)) x v w =
      g x * fderiv ℝ (fderiv ℝ f) x v w + f x * fderiv ℝ (fderiv ℝ g) x v w +
        dir w f x * dir v g x + dir v f x * dir w g x := by
  have product : dir w (fun y => f y * g y) =
      fun y => f y * dir w g y + g y * dir w f y := funext fun y =>
    real_dir_mul (hf.differentiable (by simp) y) (hg.differentiable (by simp) y) w
  have df := hf.differentiable (by simp) x
  have dg := hg.differentiable (by simp) x
  have dfw : DifferentiableAt ℝ (dir w f) x :=
    (((hf.fderiv_right (m := 1) (by simp)).differentiable (by norm_num) x).clm_apply
      (differentiableAt_const w))
  have dgw : DifferentiableAt ℝ (dir w g) x :=
    (((hg.fderiv_right (m := 1) (by simp)).differentiable (by norm_num) x).clm_apply
      (differentiableAt_const w))
  rw [← dir_twice (hf.mul hg).contDiffAt,product]
  rw [show dir v (fun y => f y * dir w g y + g y * dir w f y) x =
      dir v (fun y => f y * dir w g y) x + dir v (fun y => g y * dir w f y) x from
    DFunLike.congr_fun (fderiv_fun_add (df.mul dgw) (dg.mul dfw)) v]
  rw [real_dir_mul df dgw,real_dir_mul dg dfw,dir_twice hf.contDiffAt,dir_twice hg.contDiffAt]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem spatial_dir (h : E → ℝ) (sh : ContDiff ℝ ∞ h) (p : ℝ × E) (v : ℝ × E) :
    dir v (fun z : ℝ × E => h z.2) p = dir v.2 h p.2 := by
  change fderiv ℝ (h ∘ Prod.snd) p v = _
  rw [fderiv_comp p (sh.differentiable (by simp) _) differentiableAt_snd,fderiv_snd]
  rfl

/-- The two mixed first derivatives are both needed. This identity applies to the
compact smooth coefficient times the test, and requires no derivatives of the weak field. -/
theorem spatial_cutoff_second_derivative (a : ℝ × E → ℝ) (h : E → ℝ)
    (sa : ContDiff ℝ ∞ a) (sh : ContDiff ℝ ∞ h) (p : ℝ × E) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun z : ℝ × E => a z * h z.2)) p (0,v) (0,w) =
      h p.2 * fderiv ℝ (fderiv ℝ a) p (0,v) (0,w) +
      a p * fderiv ℝ (fderiv ℝ h) p.2 v w +
      fderiv ℝ a p (0,w) * fderiv ℝ h p.2 v +
      fderiv ℝ a p (0,v) * fderiv ℝ h p.2 w := by
  have lift : ContDiff ℝ ∞ (fun z : ℝ × E => h z.2) := sh.comp contDiff_snd
  have dhw : ContDiff ℝ ∞ (dir w h) :=
    (sh.fderiv_right (by simp)).clm_apply contDiff_const
  have fw : dir ((0,w) : ℝ × E) (fun z : ℝ × E => h z.2) = fun z => dir w h z.2 :=
    funext fun z => spatial_dir h sh z (0,w)
  have second :
      fderiv ℝ (fderiv ℝ (fun z : ℝ × E => h z.2)) p (0,v) (0,w) =
        fderiv ℝ (fderiv ℝ h) p.2 v w := by
    rw [← dir_twice lift.contDiffAt,fw,spatial_dir (dir w h) dhw]
    exact dir_twice sh.contDiffAt v w
  rw [real_dir_twice_mul sa lift,second,spatial_dir h sh,spatial_dir h sh]
  rfl

/-- The time derivative only differentiates the test coefficient. -/
theorem spatial_cutoff_first_derivative (a : ℝ × E → ℝ) (h : E → ℝ)
    (sa : ContDiff ℝ ∞ a) (sh : ContDiff ℝ ∞ h) (p v : ℝ × E) :
    fderiv ℝ (fun z : ℝ × E => a z * h z.2) p v =
      a p * fderiv ℝ h p.2 v.2 + h p.2 * fderiv ℝ a p v := by
  have lift : ContDiff ℝ ∞ (fun z : ℝ × E => h z.2) := sh.comp contDiff_snd
  exact (real_dir_mul (sa.differentiable (by simp) p)
    (lift.differentiable (by simp) p) v).trans
      (by rw [spatial_dir h sh]; rfl)

end RicciFlow.VolumeDichotomy
