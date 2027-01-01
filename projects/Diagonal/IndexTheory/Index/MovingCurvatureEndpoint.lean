import IndexTheory.Index.FramedStabilizedKernelTransition
import IndexTheory.Index.ComplexCurvatureStabilization
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.MovingCurvatureEndpoint
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The time-zero stabilized fiber in the actual fixed-kernel frame is
continuously linearly equivalent to the original affine tangent fiber. -/
def zeroKernelEquiv (G : P × E → F) (x₀ : P × E)
    (R₀ : F →L[ℝ] P × E)
    (hR₀ : (fderiv ℝ G x₀).comp R₀ = ContinuousLinearMap.id ℝ F)
    (f1 f2 : P × E → Z) (x : MovingCurvatureHomotopy.domain G x₀ R₀ hR₀)
    (W : Submodule ℝ Z) :
    ((MovingCurvatureHomotopy.family G x₀ R₀ hR₀ f1 f2 (x,0)).coprod W.subtypeL).ker ≃L[ℝ]
      ((LevelSetFredholmCriticalValues.restrictedDerivative G f2 x.val).coprod W.subtypeL).ker :=
  FramedStabilizedKernelTransition.stabilizedKernelEquiv _ _
    (MovingCurvatureHomotopy.kernelEquiv G x₀ R₀ hR₀ x) (by
      rw [MovingCurvatureHomotopy.family_identification,RestrictedCurvatureHomotopy.family_zero]) W

theorem zeroKernelEquiv_apply (G : P × E → F) (x₀ : P × E)
    (R₀ : F →L[ℝ] P × E)
    (hR₀ : (fderiv ℝ G x₀).comp R₀ = ContinuousLinearMap.id ℝ F)
    (f1 f2 : P × E → Z) (x : MovingCurvatureHomotopy.domain G x₀ R₀ hR₀)
    (W : Submodule ℝ Z)
    (k : ((MovingCurvatureHomotopy.family G x₀ R₀ hR₀ f1 f2 (x,0)).coprod W.subtypeL).ker) :
    (zeroKernelEquiv G x₀ R₀ hR₀ f1 f2 x W k).val =
      (MovingCurvatureHomotopy.kernelEquiv G x₀ R₀ hR₀ x k.val.1,k.val.2) := rfl

/-- Actual stabilization surjectivity is invariant under the genuine frame;
this is used at the endpoint of the local uniform stabilized family. -/
theorem zero_surjective (G : P × E → F) (x₀ : P × E)
    (R₀ : F →L[ℝ] P × E)
    (hR₀ : (fderiv ℝ G x₀).comp R₀ = ContinuousLinearMap.id ℝ F)
    (f1 f2 : P × E → Z) (x : MovingCurvatureHomotopy.domain G x₀ R₀ hR₀)
    (W : Submodule ℝ Z)
    (hs : Function.Surjective
      ((MovingCurvatureHomotopy.family G x₀ R₀ hR₀ f1 f2 (x,0)).coprod W.subtypeL)) :
    Function.Surjective
      ((LevelSetFredholmCriticalValues.restrictedDerivative G f2 x.val).coprod W.subtypeL) := by
  intro z
  obtain ⟨⟨v,w⟩,hv⟩ := hs z
  refine ⟨(MovingCurvatureHomotopy.kernelEquiv G x₀ R₀ hR₀ x v,w),?_⟩
  rw [MovingCurvatureHomotopy.family_identification,RestrictedCurvatureHomotopy.family_zero] at hv
  exact hv

end IndexTheory.Index.MovingCurvatureEndpoint

namespace IndexTheory.Index.ComplexMovingCurvatureEndpoint
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The literal time-zero moving fiber identifies with a real stabilization
of the same genuine complex Dirac operator. The original W coordinate and
the reconstruction through T3 are exact, including off the frame center. -/
theorem of_full_split
    (G : P × E → F) (f1 f2 : P × E → Z) (x : P × E)
    (D : E →L[ℂ] F) (b : P → F)
    (Q R : (P × E →L[ℝ] F) → Prop)
    (hs : ContDiff ℝ ∞ G ∧ ∃ U : P × E →L[ℝ] F,
      (∀ p v, U (p,v) = D v + b p) ∧ Q U ∧ R U ∧ Function.Surjective U ∧
        HasFDerivAt G U x ∧ ∃ S : F →L[ℝ] P × E,
          U.comp S = ContinuousLinearMap.id ℝ F)
    (L : P →L[ℝ] Z)
    (hf : HasFDerivAt f2 (-L.comp (ContinuousLinearMap.fst ℝ P E)) x)
    (T3 : Z →L[ℝ] P)
    (hright : L.comp T3 = ContinuousLinearMap.id ℝ Z)
    (hleft : T3.comp L = ContinuousLinearMap.id ℝ P) (W : Submodule ℝ Z)
    (x₀ : P × E) (R₀ : F →L[ℝ] P × E)
    (hR₀ : (fderiv ℝ G x₀).comp R₀ = ContinuousLinearMap.id ℝ F)
    (hx : x ∈ MovingCurvatureHomotopy.domain G x₀ R₀ hR₀) :
    ∃ B : P →L[ℝ] F, (∀ p, B p = b p) ∧
      (∃ e : ((MovingCurvatureHomotopy.family G x₀ R₀ hR₀ f1 f2 (⟨x,hx⟩,0)).coprod W.subtypeL).ker
          ≃L[ℝ] ((D.restrictScalars ℝ).coprod (B.comp (T3.comp W.subtypeL))).ker,
        (∀ k, (e k).val =
          ((MovingCurvatureHomotopy.kernelEquiv G x₀ R₀ hR₀ ⟨x,hx⟩ k.val.1).val.2,k.val.2)) ∧
        (∀ y, (MovingCurvatureHomotopy.kernelEquiv G x₀ R₀ hR₀ ⟨x,hx⟩
            (e.symm y).val.1).val.1 = T3 (W.subtypeL y.val.2))) ∧
      (Function.Surjective
          ((MovingCurvatureHomotopy.family G x₀ R₀ hR₀ f1 f2 (⟨x,hx⟩,0)).coprod W.subtypeL) →
        Function.Surjective ((D.restrictScalars ℝ).coprod (B.comp (T3.comp W.subtypeL)))) := by
  obtain ⟨_,B,hB,⟨a,ha,hi⟩,ht⟩ := ComplexCurvatureStabilization.of_full_split
    G f2 x D b Q R hs L hf T3 hright hleft W
  let z := MovingCurvatureEndpoint.zeroKernelEquiv G x₀ R₀ hR₀ f1 f2 ⟨x,hx⟩ W
  refine ⟨B,hB,⟨z.trans a,?_,?_⟩,?_⟩
  · intro k
    exact ha (z k)
  · intro y
    have hh := congrArg (fun k => k.val.1.val.1) (z.apply_symm_apply (a.symm y))
    exact hh.trans (hi y)
  · intro hu
    exact ht (MovingCurvatureEndpoint.zero_surjective G x₀ R₀ hR₀ f1 f2 ⟨x,hx⟩ W hu)

end IndexTheory.Index.ComplexMovingCurvatureEndpoint
#lint- only unusedArguments simpNF synTaut
