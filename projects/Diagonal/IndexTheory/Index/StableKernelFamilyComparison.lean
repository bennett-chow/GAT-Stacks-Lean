import IndexTheory.Index.StableKernelComparison
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.StableKernelFamilyComparison
variable {B E F V W : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (D : B → E →L[ℝ] F) (C : B → W →L[ℝ] F) (J : B → V →L[ℝ] F)

/-- Swap the two original stabilizing coordinates on the whole literal
family of doubly augmented kernels, with inherited ambient topology. -/
def swapTotalHomeomorph :
    StabilizationTransition.EnlargedTotal (fun b => (D b).coprod (C b)) J ≃ₜ
      StabilizationTransition.EnlargedTotal (fun b => (D b).coprod (J b)) C where
  toFun z := ⟨(z.val.1,((z.val.2.1.1,z.val.2.2),z.val.2.1.2)),by
    have h := z.property
    change (D z.val.1 z.val.2.1.1 + C z.val.1 z.val.2.1.2) + J z.val.1 z.val.2.2 = 0 at h
    change (D z.val.1 z.val.2.1.1 + J z.val.1 z.val.2.2) + C z.val.1 z.val.2.1.2 = 0
    rwa [add_right_comm]⟩
  invFun z := ⟨(z.val.1,((z.val.2.1.1,z.val.2.2),z.val.2.1.2)),by
    have h := z.property
    change (D z.val.1 z.val.2.1.1 + J z.val.1 z.val.2.1.2) + C z.val.1 z.val.2.2 = 0 at h
    change (D z.val.1 z.val.2.1.1 + C z.val.1 z.val.2.2) + J z.val.1 z.val.2.1.2 = 0
    rwa [add_right_comm]⟩
  left_inv z := Subtype.ext rfl
  right_inv z := Subtype.ext rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable (R : B → F →L[ℝ] E × W) (S : B → F →L[ℝ] E × V)
  (hR : ∀ b, ((D b).coprod (C b)).comp (R b) = ContinuousLinearMap.id ℝ F)
  (hS : ∀ b, ((D b).coprod (J b)).comp (S b) = ContinuousLinearMap.id ℝ F)
  (hc : Continuous C) (hj : Continuous J) (hr : Continuous R) (hs : Continuous S)

/-- One genuine whole-total-space stable comparison. Continuity is joint
in base and vector, and the fibers are the existing actual stable CLEs. -/
def totalHomeomorph :
    StabilizationTransition.SplitTotal (V := V) (fun b => (D b).coprod (C b)) ≃ₜ
      StabilizationTransition.SplitTotal (V := W) (fun b => (D b).coprod (J b)) :=
  ((StabilizationTransition.totalHomeomorph (fun b => (D b).coprod (C b)) R J
    hR hr hj).symm.trans (swapTotalHomeomorph D C J)).trans
      (StabilizationTransition.totalHomeomorph (fun b => (D b).coprod (J b)) S C hS hs hc)

theorem totalHomeomorph_base
    (z : StabilizationTransition.SplitTotal (V := V) (fun b => (D b).coprod (C b))) :
    (totalHomeomorph D C J R S hR hS hc hj hr hs z).val.1 = z.val.1 := rfl

/-- The total map agrees exactly with the actual fiberwise stable kernel
comparison; no independently chosen linear identification is substituted. -/
theorem totalHomeomorph_fiber (b : B) (x : ((D b).coprod (C b)).ker × V) :
    (totalHomeomorph D C J R S hR hS hc hj hr hs ⟨(b,(x.1.val,x.2)),x.1.property⟩).val.2 =
      (((StableKernelComparison.equivalence (D b) (C b) (J b) (R b) (S b)
        (hR b) (hS b) x).1 : E × V),
        (StableKernelComparison.equivalence (D b) (C b) (J b) (R b) (S b)
          (hR b) (hS b) x).2) := rfl

end IndexTheory.Index.StableKernelFamilyComparison

namespace IndexTheory.Index.ComplexStableKernelFamilyComparison
variable {B E F W : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (D : B → E →L[ℂ] F) (C : B → W →L[ℝ] F) (U : Submodule ℂ F)
  (R : B → F →L[ℝ] E × W) (S : B → F →L[ℂ] E × U)
  (hR : ∀ b, (((D b).restrictScalars ℝ).coprod (C b)).comp (R b) =
    ContinuousLinearMap.id ℝ F)
  (hS : ∀ b, (FiniteComplexStabilizer.complexAugmented U (D b)).comp (S b) =
    ContinuousLinearMap.id ℂ F)
  (hc : Continuous C) (hr : Continuous R) (hs : Continuous S)

/-- Whole stable kernel comparison with the genuine COMPLEX kernel on the
right. The finite real W and the realification of U are retained. -/
def totalHomeomorph :
    StabilizationTransition.SplitTotal (V := U)
      (fun b => ((D b).restrictScalars ℝ).coprod (C b)) ≃ₜ
    StabilizationTransition.SplitTotal (V := W)
      (fun b => FiniteComplexStabilizer.complexAugmented U (D b)) := by
  have hsr (b : B) :
      (((D b).restrictScalars ℝ).coprod (U.subtypeL.restrictScalars ℝ)).comp
        ((S b).restrictScalars ℝ) = ContinuousLinearMap.id ℝ F := by
    ext y
    exact congrArg (fun A : F →L[ℂ] F => A y) (hS b)
  have hscr : Continuous (fun b => (S b).restrictScalars ℝ) :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ F (E × U) ℝ ℝ).continuous.comp hs
  exact StableKernelFamilyComparison.totalHomeomorph
    (fun b => (D b).restrictScalars ℝ) C (fun _ => U.subtypeL.restrictScalars ℝ)
    R (fun b => (S b).restrictScalars ℝ) hR hsr hc continuous_const hr hscr

theorem totalHomeomorph_base
    (z : StabilizationTransition.SplitTotal (V := U)
      (fun b => ((D b).restrictScalars ℝ).coprod (C b))) :
    (totalHomeomorph D C U R S hR hS hc hr hs z).val.1 = z.val.1 := rfl

/-- Each fiber is exactly the previously constructed actual real/complex
stable comparison, with its explicit (generally nontrivial) W correction. -/
theorem totalHomeomorph_fiber (b : B)
    (x : (((D b).restrictScalars ℝ).coprod (C b)).ker × U) :
    (totalHomeomorph D C U R S hR hS hc hr hs ⟨(b,(x.1.val,x.2)),x.1.property⟩).val.2 =
      (((StableKernelComparison.realComplexEquivalence (D b) (C b) U (R b) (S b)
        (hR b) (hS b) x).1 : E × U),
        (StableKernelComparison.realComplexEquivalence (D b) (C b) U (R b) (S b)
          (hR b) (hS b) x).2) := rfl
end IndexTheory.Index.ComplexStableKernelFamilyComparison
#lint- only unusedArguments simpNF synTaut
