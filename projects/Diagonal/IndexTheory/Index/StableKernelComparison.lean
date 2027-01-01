import IndexTheory.Index.StabilizationTransition
import IndexTheory.Index.FiniteComplexStabilizer
import Mathlib.Tactic.Linter

/-! Compare different actual finite stabilizing maps through their common
double augmentation. The maps need not be injective or complex-linear. -/
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.StableKernelComparison
variable {𝕜 E F V W : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- Interchange the two original stabilizing coordinates on the literal
augmented kernel. This is an actual bounded map on the max-norm products. -/
def swapKernel (D : E →L[𝕜] F) (C : W →L[𝕜] F) (J : V →L[𝕜] F) :
    ((D.coprod C).coprod J).ker ≃L[𝕜] ((D.coprod J).coprod C).ker where
  toFun x := ⟨((x.val.1.1,x.val.2),x.val.1.2),by
    have hx := x.property
    change (D x.val.1.1 + C x.val.1.2) + J x.val.2 = 0 at hx
    change (D x.val.1.1 + J x.val.2) + C x.val.1.2 = 0
    rw [add_right_comm]
    exact hx⟩
  invFun y := ⟨((y.val.1.1,y.val.2),y.val.1.2),by
    have hy := y.property
    change (D y.val.1.1 + J y.val.1.2) + C y.val.2 = 0 at hy
    change (D y.val.1.1 + C y.val.2) + J y.val.1.2 = 0
    rw [add_right_comm]
    exact hy⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv y := by apply Subtype.ext; rfl
  map_add' x y := by apply Subtype.ext; rfl
  map_smul' r x := by apply Subtype.ext; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Different genuine stabilizations give an explicit stable kernel
equivalence. The additional factors are retained; no cancellation of their
orientation or dimension is silently performed. -/
def equivalence (D : E →L[𝕜] F) (C : W →L[𝕜] F) (J : V →L[𝕜] F)
    (R : F →L[𝕜] E × W) (S : F →L[𝕜] E × V)
    (hR : (D.coprod C).comp R = ContinuousLinearMap.id 𝕜 F)
    (hS : (D.coprod J).comp S = ContinuousLinearMap.id 𝕜 F) :
    ((D.coprod C).ker × V) ≃L[𝕜] ((D.coprod J).ker × W) :=
  ((StabilizationTransition.kernelEquiv (D.coprod C) R hR J).symm.trans
    (swapKernel D C J)).trans
      (StabilizationTransition.kernelEquiv (D.coprod J) S hS C)

/-- The remaining real stabilizing coordinate has its explicit correction
term; it is not an unspecified finite-dimensional factor. -/
theorem equivalence_stabilizer (D : E →L[𝕜] F) (C : W →L[𝕜] F) (J : V →L[𝕜] F)
    (R : F →L[𝕜] E × W) (S : F →L[𝕜] E × V)
    (hR : (D.coprod C).comp R = ContinuousLinearMap.id 𝕜 F)
    (hS : (D.coprod J).comp S = ContinuousLinearMap.id 𝕜 F)
    (x : (D.coprod C).ker × V) :
    (equivalence D C J R S hR hS x).2 = x.1.val.2 - (R (J x.2)).2 := rfl

section ComplexReference
variable {EC FC WR : Type*} [NormedAddCommGroup EC] [NormedSpace ℂ EC]
  [NormedAddCommGroup FC] [NormedSpace ℂ FC]
  [NormedAddCommGroup WR] [NormedSpace ℝ WR]

/-- Compare an arbitrary REAL stabilization of an actual complex operator
with a genuine complex stabilization in its original target. The original
real W factor remains on the right; the realification of the complex U
factor remains on the left. No orientation cancellation is claimed. -/
def realComplexEquivalence (D : EC →L[ℂ] FC) (C : WR →L[ℝ] FC)
    (U : Submodule ℂ FC) (R : FC →L[ℝ] EC × WR) (S : FC →L[ℂ] EC × U)
    (hR : ((D.restrictScalars ℝ).coprod C).comp R = ContinuousLinearMap.id ℝ FC)
    (hS : (FiniteComplexStabilizer.complexAugmented U D).comp S = ContinuousLinearMap.id ℂ FC) :
    (((D.restrictScalars ℝ).coprod C).ker × U) ≃L[ℝ]
      ((FiniteComplexStabilizer.complexAugmented U D).ker × WR) := by
  have hs : ((D.restrictScalars ℝ).coprod (U.subtypeL.restrictScalars ℝ)).comp
      (S.restrictScalars ℝ) = ContinuousLinearMap.id ℝ FC := by
    ext y
    exact congrArg (fun A : FC →L[ℂ] FC => A y) hS
  exact (equivalence (D.restrictScalars ℝ) C (U.subtypeL.restrictScalars ℝ)
    R (S.restrictScalars ℝ) hR hs).trans
      ((FiniteComplexStabilizer.referenceKernelEquiv U D).prodCongr
        (ContinuousLinearEquiv.refl ℝ WR))

/-- The exact real stabilizing coordinate survives the complex-reference
comparison, with the original bounded-right-inverse correction. -/
theorem realComplexEquivalence_stabilizer (D : EC →L[ℂ] FC) (C : WR →L[ℝ] FC)
    (U : Submodule ℂ FC) (R : FC →L[ℝ] EC × WR) (S : FC →L[ℂ] EC × U)
    (hR : ((D.restrictScalars ℝ).coprod C).comp R = ContinuousLinearMap.id ℝ FC)
    (hS : (FiniteComplexStabilizer.complexAugmented U D).comp S = ContinuousLinearMap.id ℂ FC)
    (x : ((D.restrictScalars ℝ).coprod C).ker × U) :
    (realComplexEquivalence D C U R S hR hS x).2 = x.1.val.2 - (R x.2).2 := rfl
end ComplexReference

end IndexTheory.Index.StableKernelComparison
#lint- only unusedArguments simpNF synTaut
