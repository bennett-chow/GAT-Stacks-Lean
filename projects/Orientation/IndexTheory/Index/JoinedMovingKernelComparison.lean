import IndexTheory.Index.JoinedCurvatureKernelFamily
import IndexTheory.Index.FramedStabilizedKernelTransition
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.JoinedMovingKernelComparison
open Set Topology
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [CompleteSpace (P × E)]
variable (G : P × E → F) (f₁ f₂ : P × E → Z) (x₀ : P × E)
  (R₀ : F →L[ℝ] P × E)
  (hR₀ : (fderiv ℝ G x₀).comp R₀ = ContinuousLinearMap.id ℝ F)

/-- The WHOLE local inherited-topology moving-kernel augmentation is
identified with the WHOLE joined-equation total space. The actual moving
frame, original W and exact fixed kernel projection are used. -/
def totalHomeomorph (hG : ContDiff ℝ ∞ G) (W : Submodule ℝ Z) :
    FramedStabilizedKernelTransition.ActualTotal
      (MovingCurvatureHomotopy.family G x₀ R₀ hR₀ f₁ f₂) W ≃ₜ
    StabilizedKernelAtlas.ActualTotal
      (fun xt : MovingCurvatureHomotopy.domain G x₀ R₀ hR₀ × ℝ =>
        JoinedCurvatureKernelFamily.family G f₁ f₂ W (xt.1.val,xt.2)) where
  toFun z := ⟨(z.val.1,
    (SplitKernelFamily.frame (fderiv ℝ G x₀) R₀ hR₀ (fderiv ℝ G z.val.1.1.val) z.val.2.1,z.val.2.2)),by
    apply Prod.ext
    · exact SplitKernelFamily.frame_kernel _ _ _ z.val.1.1.property z.val.2.1
    · exact z.property⟩
  invFun z := ⟨(z.val.1,
    (SplitSubmersionLevelSet.kernelProjection (fderiv ℝ G x₀) R₀ hR₀ z.val.2.1,z.val.2.2)),by
    have hg := congrArg Prod.fst z.property
    have hf := congrArg Prod.snd z.property
    change (fderiv ℝ G z.val.1.1.val) z.val.2.1 = 0 at hg
    change (JoinedCurvatureKernelFamily.ambient f₁ f₂ z.val.1.1.val z.val.1.2) z.val.2.1 +
      (z.val.2.2 : Z) = 0 at hf
    change (JoinedCurvatureKernelFamily.ambient f₁ f₂ z.val.1.1.val z.val.1.2)
      (SplitKernelFamily.frame (fderiv ℝ G x₀) R₀ hR₀ (fderiv ℝ G z.val.1.1.val)
        (SplitSubmersionLevelSet.kernelProjection (fderiv ℝ G x₀) R₀ hR₀ z.val.2.1)) +
          (z.val.2.2 : Z) = 0
    rw [SplitKernelFamily.frame_projection _ _ _ z.val.1.1.property ⟨z.val.2.1,hg⟩]
    exact hf⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · exact SplitKernelFamily.projection_frame _ _ _ z.val.1.1.property z.val.2.1
      · rfl
  right_inv z := by
    have hg := congrArg Prod.fst z.property
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · exact SplitKernelFamily.frame_projection _ _ _ z.val.1.1.property ⟨z.val.2.1,hg⟩
      · rfl
  continuous_toFun := by
    have hd : Continuous (fun x : MovingCurvatureHomotopy.domain G x₀ R₀ hR₀ =>
        (⟨fderiv ℝ G x.val,x.property⟩ : SplitKernelFamily.domain (fderiv ℝ G x₀) R₀ hR₀)) :=
      ((hG.continuous_fderiv (by simp)).comp continuous_subtype_val).subtype_mk _
    have hframe : Continuous (fun xt : MovingCurvatureHomotopy.domain G x₀ R₀ hR₀ × ℝ =>
        SplitKernelFamily.frame (fderiv ℝ G x₀) R₀ hR₀ (fderiv ℝ G xt.1.val)) :=
      (SplitKernelFamily.continuousOn_frame _ _ _).domRestrict.comp (hd.comp continuous_fst)
    have hb : Continuous (fun z : FramedStabilizedKernelTransition.ActualTotal
        (MovingCurvatureHomotopy.family G x₀ R₀ hR₀ f₁ f₂) W => z.val.1) :=
      continuous_fst.comp continuous_subtype_val
    have hv : Continuous (fun z : FramedStabilizedKernelTransition.ActualTotal
        (MovingCurvatureHomotopy.family G x₀ R₀ hR₀ f₁ f₂) W => z.val.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
    have hw : Continuous (fun z : FramedStabilizedKernelTransition.ActualTotal
        (MovingCurvatureHomotopy.family G x₀ R₀ hR₀ f₁ f₂) W => z.val.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
    exact (hb.prodMk (((hframe.comp hb).clm_apply hv).prodMk hw)).subtype_mk _
  continuous_invFun := by fun_prop

/-- Source-bound whole-space and exact actual fiber formula. This is the
interface needed to compare the prior moving charts with the joined bundle. -/
def Package (W : Submodule ℝ Z) : Prop :=
  ∃ H : FramedStabilizedKernelTransition.ActualTotal
      (MovingCurvatureHomotopy.family G x₀ R₀ hR₀ f₁ f₂) W ≃ₜ
    StabilizedKernelAtlas.ActualTotal
      (fun xt : MovingCurvatureHomotopy.domain G x₀ R₀ hR₀ × ℝ =>
        JoinedCurvatureKernelFamily.family G f₁ f₂ W (xt.1.val,xt.2)),
    (∀ z, (H z).val.1 = z.val.1) ∧
    (∀ z, (H z).val.2.2 = z.val.2.2) ∧
    (∀ z, (H z).val.2.1 =
      ((MovingCurvatureHomotopy.kernelEquiv G x₀ R₀ hR₀ z.val.1.1) z.val.2.1).val)

theorem package (hG : ContDiff ℝ ∞ G) (W : Submodule ℝ Z) : Package G f₁ f₂ x₀ R₀ hR₀ W :=
  ⟨totalHomeomorph G f₁ f₂ x₀ R₀ hR₀ hG W,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
end IndexTheory.Index.JoinedMovingKernelComparison
#lint- only unusedArguments simpNF synTaut
