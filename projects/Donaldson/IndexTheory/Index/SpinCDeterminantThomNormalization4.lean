import IndexTheory.Index.SpinCDeterminantIntegralClass4
import Mathlib.Tactic.Linter

/-! Normalize the transported class on each literal original determinant
fiber, using the pinned complex-plane cap/augmentation generator. Analytic
Chern-Weil sign calibration is still a separate obligation. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.DeterminantThomNormalization4
open Bundle Set Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology ComplexLocalThomClass
open DeterminantCircle4 DeterminantOrbitBase4 DeterminantAssociatedFiber4
open DeterminantIntegralClass4 OrbitPrincipalFiber OrbitAssociatedLine
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

def fiberInclusion (x : M) : C(ℂ,C.determinantCore.TotalSpace) :=
  ⟨fun z => ⟨x,z⟩,FiberBundle.continuous_totalSpaceMk ℂ C.determinantCore.Fiber x⟩

theorem fiberInclusion_punctured (x : M) :
    MapsTo (fiberInclusion C x) puncturedPlane (puncturedDeterminant C) := fun _ h => h

variable [CompactSpace M]

theorem thomClass_fiber (x : M) :
    integralRelativeCohomologyMap 2 (fiberInclusion C x) (fiberInclusion_punctured C x)
      (thomClass C) = normalizedClass := by
  let v : (circleCore C).TotalSpace := ⟨x,(1 : Circle)⟩
  let q := projection v
  let p : Fiber q := ⟨v,rfl⟩
  let e := evaluation (-1) q p
  let j := OrbitLineThomNormalization.fiberInclusion (X := (circleCore C).TotalSpace) (-1) q
  have hj := OrbitLineThomNormalization.fiberInclusion_mapsTo
    (X := (circleCore C).TotalSpace) (-1) q
  have he := OrbitLineFiberThom.evaluation_mapsTo (-1) q p
  have hsq : (fiberInclusion C x).comp (toContinuousMap e) = (forwardMap C).comp j := by
    apply ContinuousMap.ext
    intro a
    change (⟨x,e a⟩ : C.determinantCore.TotalSpace) =
      ⟨baseHomeomorph C q,fiberEquiv C q a⟩
    have hf : (show ℂ from fiberEquiv C q a) = e a := by
      rw [fiberEquiv_apply C q p a]
      change a p * 1 = a p
      exact mul_one _
    exact congrArg (fun z : ℂ => (⟨x,z⟩ : C.determinantCore.TotalSpace)) hf.symm
  apply (OrbitLineFiberThom.evaluationPullback_bijective (-1) q p).1
  have h₁ := LinearMap.congr_fun (integralRelativeCohomologyMap_comp 2
    (toContinuousMap e) (fiberInclusion C x) he (fiberInclusion_punctured C x)) (thomClass C)
  have h₂ := LinearMap.congr_fun (integralRelativeCohomologyMap_comp 2
    j (forwardMap C) hj (forwardMap_punctured C)) (thomClass C)
  simp only [LinearMap.comp_apply] at h₁ h₂
  have hcombined :
      OrbitLineFiberThom.evaluationPullback (-1) q p
          (integralRelativeCohomologyMap 2 (fiberInclusion C x)
            (fiberInclusion_punctured C x) (thomClass C)) =
        integralRelativeCohomologyMap 2 j hj
          (integralRelativeCohomologyMap 2 (forwardMap C) (forwardMap_punctured C) (thomClass C)) := by
    calc
      _ = integralRelativeCohomologyMap 2 ((fiberInclusion C x).comp (toContinuousMap e))
          ((fiberInclusion_punctured C x).comp he) (thomClass C) := h₁.symm
      _ = _ := by
        have hm (f : C(Line (-1) q,C.determinantCore.TotalSpace))
            (hf : MapsTo f ({0}ᶜ : Set (Line (-1) q)) (puncturedDeterminant C))
            (hfg : f = (forwardMap C).comp j) :
            integralRelativeCohomologyMap 2 f hf (thomClass C) =
              integralRelativeCohomologyMap 2 ((forwardMap C).comp j)
                ((forwardMap_punctured C).comp hj) (thomClass C) := by
          subst f
          rfl
        exact (hm _ _ hsq).trans h₂
  rw [hcombined,thomClass_recovers_original]
  exact (OrbitLineGlobalThomConstruction.thomClass_normalized (-1) q).trans
    (OrbitLineFiberThom.fiberClass_eq_evaluation (-1) q p)

theorem thomClass_fiber_cap (x : M) :
    integralZeroAugmentation (integralRelativeCohomologyCapToAbsolute puncturedPlane 2 0
      (integralRelativeCohomologyMap 2 (fiberInclusion C x) (fiberInclusion_punctured C x)
        (thomClass C)) localGenerator) = 1 := by
  rw [thomClass_fiber]
  exact augmentation_cap_normalizedClass

end IndexTheory.Index.Spin4.DeterminantThomNormalization4
#lint- only unusedArguments simpNF checkType synTaut
