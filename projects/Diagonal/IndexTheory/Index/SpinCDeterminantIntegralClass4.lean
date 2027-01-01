import IndexTheory.Index.SpinCDeterminantAssociatedHomeomorph4
import IndexTheory.Index.OrbitLineConstructedEulerClass
import Mathlib.Tactic.Linter

/-! An integral class of the original determinant line, constructed by
transporting the normalized complex Thom class and pulling back by its actual
zero section. Its curvature comparison and tensor/twist laws are not assumed. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.DeterminantIntegralClass4
open Bundle Set Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology
open DeterminantCircle4 DeterminantOrbitBase4 DeterminantAssociatedFiber4
open DeterminantAssociatedHomeomorph4 OrbitPrincipalFiber OrbitAssociatedLine
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

def puncturedDeterminant : Set C.determinantCore.TotalSpace := {p | p.snd ≠ 0}

def forwardMap :
    C(TotalSpace ℂ (Line (X := (circleCore C).TotalSpace) (-1)),C.determinantCore.TotalSpace) :=
  ⟨totalHomeomorph C,(totalHomeomorph C).continuous⟩

def inverseMap :
    C(C.determinantCore.TotalSpace,TotalSpace ℂ (Line (X := (circleCore C).TotalSpace) (-1))) :=
  ⟨(totalHomeomorph C).symm,(totalHomeomorph C).symm.continuous⟩

theorem forwardMap_punctured : MapsTo (forwardMap C)
    (OrbitLineSmallPair.puncturedTotal (X := (circleCore C).TotalSpace) (-1))
    (puncturedDeterminant C) := by
  intro a ha
  exact (fiberEquiv_ne_zero_iff C a.proj a.snd).mpr ha

theorem inverseMap_punctured : MapsTo (inverseMap C) (puncturedDeterminant C)
    (OrbitLineSmallPair.puncturedTotal (X := (circleCore C).TotalSpace) (-1)) := by
  intro p hp h
  change ((totalHomeomorph C).symm p).snd = 0 at h
  have hh : (totalHomeomorph C ((totalHomeomorph C).symm p)).snd = 0 := by
    change fiberEquiv C ((totalHomeomorph C).symm p).proj
      ((totalHomeomorph C).symm p).snd = 0
    rw [h,map_zero]
  rw [(totalHomeomorph C).apply_symm_apply] at hh
  exact hp hh

def zeroSection : C(M,C.determinantCore.TotalSpace) :=
  ⟨Bundle.zeroSection ℂ C.determinantCore.Fiber,Bundle.Trivialization.continuous_zeroSection ℂ⟩

def inverseBase : C(M,QuotientBase (X := (circleCore C).TotalSpace)) :=
  ⟨(baseHomeomorph C).symm,(baseHomeomorph C).symm.continuous⟩

theorem forward_zero (q : QuotientBase (X := (circleCore C).TotalSpace)) :
    forwardMap C (Bundle.zeroSection ℂ (Line (-1)) q) =
      zeroSection C (baseHomeomorph C q) := by
  change (⟨baseHomeomorph C q,fiberEquiv C q 0⟩ : C.determinantCore.TotalSpace) = _
  rw [map_zero]
  rfl

theorem inverse_zero :
    (inverseMap C).comp (zeroSection C) =
      (OrbitLineEulerPullback.zeroSectionMap (X := (circleCore C).TotalSpace) (-1)).comp
        (inverseBase C) := by
  apply ContinuousMap.ext
  intro x
  apply (totalHomeomorph C).injective
  change totalHomeomorph C ((totalHomeomorph C).symm (zeroSection C x)) =
    forwardMap C (Bundle.zeroSection ℂ (Line (-1)) ((baseHomeomorph C).symm x))
  rw [(totalHomeomorph C).apply_symm_apply,forward_zero,(baseHomeomorph C).apply_symm_apply]

variable [CompactSpace M]

/-- Integral relative Thom class on the ORIGINAL determinant total-space pair. -/
def thomClass : integralRelativeCohomology 2 (puncturedDeterminant C) :=
  integralRelativeCohomologyMap 2 (inverseMap C) (inverseMap_punctured C)
    (OrbitLineGlobalThomConstruction.thomClass (X := (circleCore C).TotalSpace) (-1))

/-- The zero-section class in the original integral singular H2 of M. -/
def firstChernClass : integralSingularCohomology 2 M :=
  integralSingularCohomologyMap 2 (zeroSection C)
    (integralRelativeToAbsoluteCohomology 2 (puncturedDeterminant C) (thomClass C))

theorem firstChernClass_eq_original_euler :
    firstChernClass C = integralSingularCohomologyMap 2 (inverseBase C)
      (OrbitLineConstructedEulerClass.eulerClass (X := (circleCore C).TotalSpace) (-1)) := by
  have hn := LinearMap.congr_fun (integralRelativeToAbsoluteCohomology_natural 2
    (inverseMap C) (inverseMap_punctured C))
    (OrbitLineGlobalThomConstruction.thomClass (X := (circleCore C).TotalSpace) (-1))
  simp only [LinearMap.comp_apply] at hn
  change integralSingularCohomologyMap 2 (zeroSection C)
    (integralRelativeToAbsoluteCohomology 2 (puncturedDeterminant C)
      (integralRelativeCohomologyMap 2 (inverseMap C) (inverseMap_punctured C) _)) = _
  rw [hn,← LinearMap.comp_apply,← integralSingularCohomologyMap_comp,
    inverse_zero,integralSingularCohomologyMap_comp,LinearMap.comp_apply]
  rfl

theorem thomClass_recovers_original :
    integralRelativeCohomologyMap 2 (forwardMap C) (forwardMap_punctured C) (thomClass C) =
      OrbitLineGlobalThomConstruction.thomClass (X := (circleCore C).TotalSpace) (-1) := by
  unfold thomClass
  rw [← LinearMap.comp_apply,← integralRelativeCohomologyMap_comp]
  have h : (inverseMap C).comp (forwardMap C) = ContinuousMap.id _ := by
    apply ContinuousMap.ext
    intro a
    exact (totalHomeomorph C).symm_apply_apply a
  simp only [h,integralRelativeCohomologyMap_id,LinearMap.id_apply]

end IndexTheory.Index.Spin4.DeterminantIntegralClass4
#lint- only unusedArguments simpNF checkType synTaut
