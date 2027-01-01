import IndexTheory.Index.KernelFrameTransition
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option synthInstance.maxSize 256
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.FramedStabilizedKernelTransition
open Set Topology
variable {E₀ E₁ F : Type*}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem apply_relation (A₀ : E₀ →L[ℝ] F) (A₁ : E₁ →L[ℝ] F)
    (e : E₀ ≃L[ℝ] E₁) (h : A₁.comp e.toContinuousLinearMap = A₀) (v : E₀) :
    A₁ (e v) = A₀ v := congrArg (fun T : E₀ →L[ℝ] F => T v) h

private theorem inverse_relation (A₀ : E₀ →L[ℝ] F) (A₁ : E₁ →L[ℝ] F)
    (e : E₀ ≃L[ℝ] E₁) (h : A₁.comp e.toContinuousLinearMap = A₀) :
    A₀.comp e.symm.toContinuousLinearMap = A₁ := by
  ext v : 1
  change A₀ (e.symm v) = A₁ v
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    (apply_relation A₀ A₁ e h (e.symm v)).symm

private def kernelMap (A₀ : E₀ →L[ℝ] F) (A₁ : E₁ →L[ℝ] F)
    (e : E₀ ≃L[ℝ] E₁) (h : A₁.comp e.toContinuousLinearMap = A₀) : A₀.ker →L[ℝ] A₁.ker :=
  (e.toContinuousLinearMap.comp A₀.ker.subtypeL).codRestrict A₁.ker (by
    intro v
    change A₁ (e v) = 0
    rw [apply_relation A₀ A₁ e h]
    exact v.property)

/-- Restrict the actual ambient intertwining equivalence to the actual kernels. -/
def kernelEquiv (A₀ : E₀ →L[ℝ] F) (A₁ : E₁ →L[ℝ] F)
    (e : E₀ ≃L[ℝ] E₁) (h : A₁.comp e.toContinuousLinearMap = A₀) : A₀.ker ≃L[ℝ] A₁.ker :=
  ContinuousLinearEquiv.equivOfInverse (kernelMap A₀ A₁ e h)
    (kernelMap A₁ A₀ e.symm (inverse_relation A₀ A₁ e h))
    (by intro v; apply Subtype.ext; exact e.symm_apply_apply v.val)
    (by intro v; apply Subtype.ext; exact e.apply_symm_apply v.val)

/-- Preserve the SAME original-target stabilizer, acting only on the actual
source coordinate. The resulting map restricts to genuine augmented kernels. -/
def stabilizedKernelEquiv (A₀ : E₀ →L[ℝ] F) (A₁ : E₁ →L[ℝ] F)
    (e : E₀ ≃L[ℝ] E₁) (h : A₁.comp e.toContinuousLinearMap = A₀)
    (W : Submodule ℝ F) : (A₀.coprod W.subtypeL).ker ≃L[ℝ] (A₁.coprod W.subtypeL).ker :=
  kernelEquiv (A₀.coprod W.subtypeL) (A₁.coprod W.subtypeL)
    (e.prodCongr (ContinuousLinearEquiv.refl ℝ W)) (by
      apply ContinuousLinearMap.ext
      intro v
      change A₁ (e v.1) + (v.2 : F) = A₀ v.1 + (v.2 : F)
      rw [apply_relation A₀ A₁ e h])

theorem stabilizedKernelEquiv_apply (A₀ : E₀ →L[ℝ] F) (A₁ : E₁ →L[ℝ] F)
    (e : E₀ ≃L[ℝ] E₁) (h : A₁.comp e.toContinuousLinearMap = A₀)
    (W : Submodule ℝ F) (v : (A₀.coprod W.subtypeL).ker) :
    (stabilizedKernelEquiv A₀ A₁ e h W v : E₁ × W) = (e v.val.1,v.val.2) := rfl

section Family
variable {P : Type*} [TopologicalSpace P]

/-- Literal augmented-kernel total space with inherited ambient topology. -/
abbrev ActualTotal (A : P → E₀ →L[ℝ] F) (W : Submodule ℝ F) :=
  {pv : P × (E₀ × W) // A pv.1 pv.2.1 + (pv.2.2 : F) = 0}

/-- The entire overlap identification, jointly continuous in base and vector,
is an actual homeomorphism of the literal augmented-kernel subsets. -/
def totalHomeomorph (A₀ : P → E₀ →L[ℝ] F) (A₁ : P → E₁ →L[ℝ] F)
    (e : P → E₀ ≃L[ℝ] E₁)
    (he : Continuous (fun p => (e p).toContinuousLinearMap))
    (hi : Continuous (fun p => (e p).symm.toContinuousLinearMap))
    (h : ∀ p, (A₁ p).comp (e p).toContinuousLinearMap = A₀ p)
    (W : Submodule ℝ F) : ActualTotal A₀ W ≃ₜ ActualTotal A₁ W where
  toFun z := ⟨(z.val.1,((e z.val.1) z.val.2.1,z.val.2.2)),by
    rw [apply_relation (A₀ z.val.1) (A₁ z.val.1) (e z.val.1) (h z.val.1)]
    exact z.property⟩
  invFun z := ⟨(z.val.1,((e z.val.1).symm z.val.2.1,z.val.2.2)),by
    rw [apply_relation (A₁ z.val.1) (A₀ z.val.1) (e z.val.1).symm
      (inverse_relation (A₀ z.val.1) (A₁ z.val.1) (e z.val.1) (h z.val.1))]
    exact z.property⟩
  left_inv z := by
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext ((e z.val.1).symm_apply_apply z.val.2.1) rfl)
  right_inv z := by
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext ((e z.val.1).apply_symm_apply z.val.2.1) rfl)
  continuous_toFun := by
    have hp : Continuous (fun z : ActualTotal A₀ W => z.val.1) :=
      continuous_fst.comp continuous_subtype_val
    have hv : Continuous (fun z : ActualTotal A₀ W => z.val.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
    have hw : Continuous (fun z : ActualTotal A₀ W => z.val.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
    exact (hp.prodMk (((he.comp hp).clm_apply hv).prodMk hw)).subtype_mk _
  continuous_invFun := by
    have hp : Continuous (fun z : ActualTotal A₁ W => z.val.1) :=
      continuous_fst.comp continuous_subtype_val
    have hv : Continuous (fun z : ActualTotal A₁ W => z.val.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
    have hw : Continuous (fun z : ActualTotal A₁ W => z.val.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
    exact (hp.prodMk (((hi.comp hp).clm_apply hv).prodMk hw)).subtype_mk _

theorem totalHomeomorph_base (A₀ : P → E₀ →L[ℝ] F) (A₁ : P → E₁ →L[ℝ] F)
    (e : P → E₀ ≃L[ℝ] E₁)
    (he : Continuous (fun p => (e p).toContinuousLinearMap))
    (hi : Continuous (fun p => (e p).symm.toContinuousLinearMap))
    (h : ∀ p, (A₁ p).comp (e p).toContinuousLinearMap = A₀ p)
    (W : Submodule ℝ F) (z : ActualTotal A₀ W) :
    (totalHomeomorph A₀ A₁ e he hi h W z).val.1 = z.val.1 := rfl

theorem totalHomeomorph_stabilizer (A₀ : P → E₀ →L[ℝ] F) (A₁ : P → E₁ →L[ℝ] F)
    (e : P → E₀ ≃L[ℝ] E₁)
    (he : Continuous (fun p => (e p).toContinuousLinearMap))
    (hi : Continuous (fun p => (e p).symm.toContinuousLinearMap))
    (h : ∀ p, (A₁ p).comp (e p).toContinuousLinearMap = A₀ p)
    (W : Submodule ℝ F) (z : ActualTotal A₀ W) :
    (totalHomeomorph A₀ A₁ e he hi h W z).val.2.2 = z.val.2.2 := rfl

theorem totalHomeomorph_fiber (A₀ : P → E₀ →L[ℝ] F) (A₁ : P → E₁ →L[ℝ] F)
    (e : P → E₀ ≃L[ℝ] E₁)
    (he : Continuous (fun p => (e p).toContinuousLinearMap))
    (hi : Continuous (fun p => (e p).symm.toContinuousLinearMap))
    (h : ∀ p, (A₁ p).comp (e p).toContinuousLinearMap = A₀ p)
    (W : Submodule ℝ F) (p : P) (v : ((A₀ p).coprod W.subtypeL).ker) :
    (totalHomeomorph A₀ A₁ e he hi h W ⟨(p,v.val),v.property⟩).val.2 =
      (stabilizedKernelEquiv (A₀ p) (A₁ p) (e p) (h p) W v : E₁ × W) := rfl

end Family
section Curvature
open scoped ContDiff
variable {P V Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [CompleteSpace (P × V)]
  (G : P × V → F) (x₀ x₁ : P × V)
  (S₀ S₁ : F →L[ℝ] P × V)
  (hs₀ : (fderiv ℝ G x₀).comp S₀ = ContinuousLinearMap.id ℝ F)
  (hs₁ : (fderiv ℝ G x₁).comp S₁ = ContinuousLinearMap.id ℝ F)
  (hG : ContDiff ℝ ∞ G) (f1 f2 : P × V → Z)

/-- Actual jointly continuous stabilized overlap map for the curvature
homotopy. The parameter is the original overlap point and real homotopy time;
the original self-dual-target stabilizer W is fixed identically. -/
def curvatureTotalHomeomorph (W : Submodule ℝ Z) :
    ActualTotal (fun xt : KernelFrameTransition.pointOverlap G x₀ x₁ S₀ S₁ hs₀ hs₁ × ℝ =>
      MovingCurvatureHomotopy.family G x₀ S₀ hs₀ f1 f2 (⟨xt.1.val,xt.1.property.1⟩,xt.2)) W ≃ₜ
    ActualTotal (fun xt : KernelFrameTransition.pointOverlap G x₀ x₁ S₀ S₁ hs₀ hs₁ × ℝ =>
      MovingCurvatureHomotopy.family G x₁ S₁ hs₁ f1 f2 (⟨xt.1.val,xt.1.property.2⟩,xt.2)) W :=
  totalHomeomorph
    (fun xt : KernelFrameTransition.pointOverlap G x₀ x₁ S₀ S₁ hs₀ hs₁ × ℝ =>
      MovingCurvatureHomotopy.family G x₀ S₀ hs₀ f1 f2 (⟨xt.1.val,xt.1.property.1⟩,xt.2))
    (fun xt : KernelFrameTransition.pointOverlap G x₀ x₁ S₀ S₁ hs₀ hs₁ × ℝ =>
      MovingCurvatureHomotopy.family G x₁ S₁ hs₁ f1 f2 (⟨xt.1.val,xt.1.property.2⟩,xt.2))
    (fun xt => KernelFrameTransition.pointTransition G x₀ x₁ S₀ S₁ hs₀ hs₁ xt.1)
    ((KernelFrameTransition.continuous_pointTransition G x₀ x₁ S₀ S₁ hs₀ hs₁ hG).comp continuous_fst)
    ((KernelFrameTransition.continuous_pointTransition_symm G x₀ x₁ S₀ S₁ hs₀ hs₁ hG).comp continuous_fst)
    (fun xt => KernelFrameTransition.curvature_naturality G x₀ x₁ S₀ S₁ hs₀ hs₁ f1 f2 xt.1 xt.2) W

include hG in
/-- Source-bound package tying the total overlap map to the actual fiberwise
CLE and to the unchanged base and original stabilizer coordinates. -/
theorem curvature_package (W : Submodule ℝ Z) :
    let L₀ := fun xt : KernelFrameTransition.pointOverlap G x₀ x₁ S₀ S₁ hs₀ hs₁ × ℝ =>
      MovingCurvatureHomotopy.family G x₀ S₀ hs₀ f1 f2 (⟨xt.1.val,xt.1.property.1⟩,xt.2)
    let L₁ := fun xt : KernelFrameTransition.pointOverlap G x₀ x₁ S₀ S₁ hs₀ hs₁ × ℝ =>
      MovingCurvatureHomotopy.family G x₁ S₁ hs₁ f1 f2 (⟨xt.1.val,xt.1.property.2⟩,xt.2)
    ∃ e : ActualTotal L₀ W ≃ₜ ActualTotal L₁ W,
      (∀ z, (e z).val.1 = z.val.1) ∧
      (∀ z, (e z).val.2.2 = z.val.2.2) ∧
      ∃ φ : ∀ xt, ((L₀ xt).coprod W.subtypeL).ker ≃L[ℝ] ((L₁ xt).coprod W.subtypeL).ker,
        ∀ xt (v : ((L₀ xt).coprod W.subtypeL).ker),
          (e ⟨(xt,v.val),v.property⟩).val.2 = (φ xt v : (fderiv ℝ G x₁).ker × W) := by
  refine ⟨curvatureTotalHomeomorph G x₀ x₁ S₀ S₁ hs₀ hs₁ hG f1 f2 W,
    fun _ => rfl,fun _ => rfl,?_,?_⟩
  · intro xt
    exact stabilizedKernelEquiv _ _
      (KernelFrameTransition.pointTransition G x₀ x₁ S₀ S₁ hs₀ hs₁ xt.1)
      (KernelFrameTransition.curvature_naturality G x₀ x₁ S₀ S₁ hs₀ hs₁ f1 f2 xt.1 xt.2) W
  · intro xt v
    rfl

end Curvature
/-- The literal whole-total-space overlap statement, named to keep genuine
SW specialization from reducing concrete choice proofs during elaboration.
Its definition displays the actual carriers, inherited topology, unchanged
W coordinate and exact fiber map; it adds no premise. -/
def CurvaturePackage
    {P V F Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (G : P × V → F) (x₀ x₁ : P × V)
    (R₀ R₁ : F →L[ℝ] P × V)
    (h₀ : (fderiv ℝ G x₀).comp R₀ = ContinuousLinearMap.id ℝ F)
    (h₁ : (fderiv ℝ G x₁).comp R₁ = ContinuousLinearMap.id ℝ F)
    (f1 f2 : P × V → Z) (W : Submodule ℝ Z) : Prop :=
    let L₀ := fun xt : KernelFrameTransition.pointOverlap G x₀ x₁ R₀ R₁ h₀ h₁ × ℝ =>
      MovingCurvatureHomotopy.family G x₀ R₀ h₀ f1 f2 (⟨xt.1.val,xt.1.property.1⟩,xt.2)
    let L₁ := fun xt : KernelFrameTransition.pointOverlap G x₀ x₁ R₀ R₁ h₀ h₁ × ℝ =>
      MovingCurvatureHomotopy.family G x₁ R₁ h₁ f1 f2 (⟨xt.1.val,xt.1.property.2⟩,xt.2)
    ∃ e : FramedStabilizedKernelTransition.ActualTotal L₀ W ≃ₜ
        FramedStabilizedKernelTransition.ActualTotal L₁ W,
      (∀ z, (e z).val.1 = z.val.1) ∧
      (∀ z, (e z).val.2.2 = z.val.2.2) ∧
      ∃ φ : ∀ xt, ((L₀ xt).coprod W.subtypeL).ker ≃L[ℝ] ((L₁ xt).coprod W.subtypeL).ker,
        ∀ xt (v : ((L₀ xt).coprod W.subtypeL).ker),
          (e ⟨(xt,v.val),v.property⟩).val.2 = (φ xt v : (fderiv ℝ G x₁).ker × W)

end IndexTheory.Index.FramedStabilizedKernelTransition
#lint- only unusedArguments simpNF synTaut
