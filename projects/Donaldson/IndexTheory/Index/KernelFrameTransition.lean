import IndexTheory.Index.MovingCurvatureHomotopy
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option synthInstance.maxSize 256
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.KernelFrameTransition
open scoped ContDiff
open Set Topology
variable {E F Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable (D₀ : E →L[ℝ] F) (R₀ : F →L[ℝ] E)
  (h₀ : D₀.comp R₀ = ContinuousLinearMap.id ℝ F)
  (D₁ : E →L[ℝ] F) (R₁ : F →L[ℝ] E)
  (h₁ : D₁.comp R₁ = ContinuousLinearMap.id ℝ F)

/-- Change between two actual local kernel frames over their common operator. -/
def transition {T : E →L[ℝ] F}
    (hT₀ : T ∈ SplitKernelFamily.domain D₀ R₀ h₀)
    (hT₁ : T ∈ SplitKernelFamily.domain D₁ R₁ h₁) : D₀.ker ≃L[ℝ] D₁.ker :=
  (SplitKernelFamily.kernelEquiv D₀ R₀ h₀ hT₀).trans
    (SplitKernelFamily.kernelEquiv D₁ R₁ h₁ hT₁).symm

theorem transition_self {T : E →L[ℝ] F}
    (hT : T ∈ SplitKernelFamily.domain D₀ R₀ h₀) :
    transition D₀ R₀ h₀ D₀ R₀ h₀ hT hT = ContinuousLinearEquiv.refl ℝ D₀.ker := by
  ext v
  exact congrArg Subtype.val ((SplitKernelFamily.kernelEquiv D₀ R₀ h₀ hT).symm_apply_apply v)

theorem transition_symm {T : E →L[ℝ] F}
    (hT₀ : T ∈ SplitKernelFamily.domain D₀ R₀ h₀)
    (hT₁ : T ∈ SplitKernelFamily.domain D₁ R₁ h₁) :
    (transition D₀ R₀ h₀ D₁ R₁ h₁ hT₀ hT₁).symm =
      transition D₁ R₁ h₁ D₀ R₀ h₀ hT₁ hT₀ := rfl

/-- The overlap map is a fixed bounded projection composed with the actual
varying ambient kernel frame. -/
theorem transition_formula {T : E →L[ℝ] F}
    (hT₀ : T ∈ SplitKernelFamily.domain D₀ R₀ h₀)
    (hT₁ : T ∈ SplitKernelFamily.domain D₁ R₁ h₁) :
    (transition D₀ R₀ h₀ D₁ R₁ h₁ hT₀ hT₁).toContinuousLinearMap =
      (SplitSubmersionLevelSet.kernelProjection D₁ R₁ h₁).comp
        (SplitKernelFamily.frame D₀ R₀ h₀ T) := by
  ext v
  rfl

/-- The exact ambient vector is independent of the chosen kernel frame. -/
theorem frame_transition {T : E →L[ℝ] F}
    (hT₀ : T ∈ SplitKernelFamily.domain D₀ R₀ h₀)
    (hT₁ : T ∈ SplitKernelFamily.domain D₁ R₁ h₁) (v : D₀.ker) :
    SplitKernelFamily.frame D₁ R₁ h₁ T
      (transition D₀ R₀ h₀ D₁ R₁ h₁ hT₀ hT₁ v) =
        SplitKernelFamily.frame D₀ R₀ h₀ T v := by
  exact SplitKernelFamily.frame_projection D₁ R₁ h₁ hT₁
    (SplitKernelFamily.kernelEquiv D₀ R₀ h₀ hT₀ v)

theorem continuous_transition [CompleteSpace E] :
    Continuous (fun T : {T : E →L[ℝ] F // T ∈ SplitKernelFamily.domain D₀ R₀ h₀ ∧ T ∈ SplitKernelFamily.domain D₁ R₁ h₁} =>
      (transition D₀ R₀ h₀ D₁ R₁ h₁ T.property.1 T.property.2).toContinuousLinearMap) := by
  have hc : Continuous (fun T : {T : E →L[ℝ] F // T ∈ SplitKernelFamily.domain D₀ R₀ h₀ ∧ T ∈ SplitKernelFamily.domain D₁ R₁ h₁} =>
      (⟨T.val,T.property.1⟩ : SplitKernelFamily.domain D₀ R₀ h₀)) :=
    continuous_subtype_val.subtype_mk _
  have hf := (SplitKernelFamily.continuousOn_frame D₀ R₀ h₀).domRestrict.comp hc
  simp_rw [transition_formula]
  exact continuous_const.clm_comp hf

/-- Strict cocycle on actual triple overlaps; no sign or quotient is hidden. -/
theorem transition_cocycle
    (D₂ : E →L[ℝ] F) (R₂ : F →L[ℝ] E)
    (h₂ : D₂.comp R₂ = ContinuousLinearMap.id ℝ F)
    {T : E →L[ℝ] F}
    (hT₀ : T ∈ SplitKernelFamily.domain D₀ R₀ h₀)
    (hT₁ : T ∈ SplitKernelFamily.domain D₁ R₁ h₁)
    (hT₂ : T ∈ SplitKernelFamily.domain D₂ R₂ h₂) :
    (transition D₀ R₀ h₀ D₁ R₁ h₁ hT₀ hT₁).trans
      (transition D₁ R₁ h₁ D₂ R₂ h₂ hT₁ hT₂) =
        transition D₀ R₀ h₀ D₂ R₂ h₂ hT₀ hT₂ := by
  ext v
  simp only [transition, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Every actual ambient bounded operator, including the curvature homotopy,
intertwines exactly under the overlap change. -/
theorem operator_naturality {T : E →L[ℝ] F}
    (hT₀ : T ∈ SplitKernelFamily.domain D₀ R₀ h₀)
    (hT₁ : T ∈ SplitKernelFamily.domain D₁ R₁ h₁)
    (L : E →L[ℝ] Z) :
    (L.comp (SplitKernelFamily.frame D₁ R₁ h₁ T)).comp
      (transition D₀ R₀ h₀ D₁ R₁ h₁ hT₀ hT₁).toContinuousLinearMap =
        L.comp (SplitKernelFamily.frame D₀ R₀ h₀ T) := by
  ext v
  exact congrArg L (frame_transition D₀ R₀ h₀ D₁ R₁ h₁ hT₀ hT₁ v)


section Points
variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (G : P × V → F) (x₀ x₁ : P × V)
  (S₀ S₁ : F →L[ℝ] P × V)
  (hs₀ : (fderiv ℝ G x₀).comp S₀ = ContinuousLinearMap.id ℝ F)
  (hs₁ : (fderiv ℝ G x₁).comp S₁ = ContinuousLinearMap.id ℝ F)

abbrev pointOverlap := MovingCurvatureHomotopy.domain G x₀ S₀ hs₀ ∩
  MovingCurvatureHomotopy.domain G x₁ S₁ hs₁

def pointTransition (x : pointOverlap G x₀ x₁ S₀ S₁ hs₀ hs₁) :
    (fderiv ℝ G x₀).ker ≃L[ℝ] (fderiv ℝ G x₁).ker :=
  transition (fderiv ℝ G x₀) S₀ hs₀ (fderiv ℝ G x₁) S₁ hs₁ x.property.1 x.property.2

theorem continuous_pointTransition [CompleteSpace (P × V)] (hG : ContDiff ℝ ∞ G) :
    Continuous (fun x : pointOverlap G x₀ x₁ S₀ S₁ hs₀ hs₁ =>
      (pointTransition G x₀ x₁ S₀ S₁ hs₀ hs₁ x).toContinuousLinearMap) := by
  change Continuous (fun x : pointOverlap G x₀ x₁ S₀ S₁ hs₀ hs₁ =>
    (SplitSubmersionLevelSet.kernelProjection (fderiv ℝ G x₁) S₁ hs₁).comp
      (SplitKernelFamily.frame (fderiv ℝ G x₀) S₀ hs₀ (fderiv ℝ G x.val)))
  have hc : Continuous (fun x : pointOverlap G x₀ x₁ S₀ S₁ hs₀ hs₁ =>
      (⟨fderiv ℝ G x.val,x.property.1⟩ : SplitKernelFamily.domain (fderiv ℝ G x₀) S₀ hs₀)) :=
    ((hG.continuous_fderiv (by simp)).comp continuous_subtype_val).subtype_mk _
  exact continuous_const.clm_comp
    ((SplitKernelFamily.continuousOn_frame (fderiv ℝ G x₀) S₀ hs₀).domRestrict.comp hc)

theorem continuous_pointTransition_symm [CompleteSpace (P × V)] (hG : ContDiff ℝ ∞ G) :
    Continuous (fun x : pointOverlap G x₀ x₁ S₀ S₁ hs₀ hs₁ =>
      (pointTransition G x₀ x₁ S₀ S₁ hs₀ hs₁ x).symm.toContinuousLinearMap) := by
  change Continuous (fun x : pointOverlap G x₀ x₁ S₀ S₁ hs₀ hs₁ =>
    (SplitSubmersionLevelSet.kernelProjection (fderiv ℝ G x₀) S₀ hs₀).comp
      (SplitKernelFamily.frame (fderiv ℝ G x₁) S₁ hs₁ (fderiv ℝ G x.val)))
  have hc : Continuous (fun x : pointOverlap G x₀ x₁ S₀ S₁ hs₀ hs₁ =>
      (⟨fderiv ℝ G x.val,x.property.2⟩ : SplitKernelFamily.domain (fderiv ℝ G x₁) S₁ hs₁)) :=
    ((hG.continuous_fderiv (by simp)).comp continuous_subtype_val).subtype_mk _
  exact continuous_const.clm_comp
    ((SplitKernelFamily.continuousOn_frame (fderiv ℝ G x₁) S₁ hs₁).domRestrict.comp hc)

/-- Exact naturality of the actual curvature homotopy on overlapping local
moving-kernel coordinates, for every real homotopy parameter. -/
theorem curvature_naturality (f1 f2 : P × V → Z)
    (x : pointOverlap G x₀ x₁ S₀ S₁ hs₀ hs₁) (t : ℝ) :
    (MovingCurvatureHomotopy.family G x₁ S₁ hs₁ f1 f2 (⟨x.val,x.property.2⟩,t)).comp
      (pointTransition G x₀ x₁ S₀ S₁ hs₀ hs₁ x).toContinuousLinearMap =
        MovingCurvatureHomotopy.family G x₀ S₀ hs₀ f1 f2 (⟨x.val,x.property.1⟩,t) :=
  operator_naturality (fderiv ℝ G x₀) S₀ hs₀ (fderiv ℝ G x₁) S₁ hs₁
    x.property.1 x.property.2
    (fderiv ℝ f2 x.val + t • (fderiv ℝ f1 x.val - fderiv ℝ f2 x.val))
end Points

end IndexTheory.Index.KernelFrameTransition
#lint- only unusedArguments simpNF synTaut
