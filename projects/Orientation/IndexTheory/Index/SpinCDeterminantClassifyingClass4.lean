import IndexTheory.Index.SpinCDeterminantClassifyingSphere4
import IndexTheory.Index.SpinCDeterminantIntegralClass4
import IndexTheory.Index.OriginalHopfClassNaturality
import Mathlib.Tactic.Linter

/-! The finite sphere map classifies the independently constructed integral
determinant class: its pullback is the constructed weight-minus-one Hopf class
on the actual finite complex projectivization. This is a proved class
identity, not a curvature comparison premise. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.DeterminantClassifyingClass4
open Bundle Set Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology OrbitPrincipalFiber
open DeterminantCircle4 DeterminantOrbitBase4 DeterminantIntegralClass4
open DeterminantClassifyingCoordinates4 DeterminantClassifyingSphere4
open IndexTheory.Donaldson.ComplexProjectiveLink
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  {ι : Type} (C : SpinCCocycle4 I M ι)
  (ρ : SmoothPartitionOfUnity ι I M univ) (hρ : ρ.IsSubordinate C.baseSet)

local instance sphereFree : IsCancelSMul Circle (UnitSphere (Active ρ → ℂ)) :=
  SphereOrbitPrincipalBundle.freeAction
local instance sphereBundle : FiberBundle Circle (Fiber (X := UnitSphere (Active ρ → ℂ))) :=
  SphereOrbitPrincipalBundle.fiberBundle
local instance spherePrincipal : Bundle.IsPrincipalBundle (Fiber (X := UnitSphere (Active ρ → ℂ))) :=
  SphereOrbitPrincipalBundle.principalBundle
local instance sphereCompact : CompactSpace (QuotientBase (X := UnitSphere (Active ρ → ℂ))) :=
  SphereOrbitPrincipalBundle.compactQuotient

def nativeMap : C(M,QuotientBase (X := UnitSphere (Active ρ → ℂ))) :=
  (OrbitLineEulerPullback.baseMap (sphereMap C ρ) (sphereMap_equivariant C ρ)
    (continuous_sphereMap C ρ hρ)).comp (inverseBase C)

def classifyingMap : C(M,Projectivization ℂ (Active ρ → ℂ)) :=
  ⟨fun x => quotientHomeomorph (nativeMap C ρ hρ x),
    quotientHomeomorph.continuous.comp (nativeMap C ρ hρ).continuous⟩

theorem classifyingMap_projection (p : (circleCore C).TotalSpace) :
    classifyingMap C ρ hρ p.proj =
      Projectivization.mk ℂ (vector C ρ p) (vector_ne_zero C ρ p) := by
  have hi : (baseHomeomorph C).symm p.proj = OrbitPrincipalFiber.projection p :=
    (baseHomeomorph C).injective (by simp only [Homeomorph.apply_symm_apply,
      baseHomeomorph_projection])
  change quotientHomeomorph
    (OrbitLinePullback.baseMap (sphereMap C ρ) (sphereMap_equivariant C ρ)
      ((baseHomeomorph C).symm p.proj)) = _
  rw [hi]
  exact projection_sphereMap C ρ p

theorem native_base_square :
    (OriginalHopfConstructedClass.baseMap (ContinuousMap.id (UnitSphere (Active ρ → ℂ)))
      (fun _ _ => rfl)).comp (classifyingMap C ρ hρ) = nativeMap C ρ hρ := by
  apply ContinuousMap.ext
  intro x
  change OriginalHopfConstructedClass.baseMap (ContinuousMap.id (UnitSphere (Active ρ → ℂ)))
    (fun _ _ => rfl) (quotientHomeomorph (nativeMap C ρ hρ x)) = nativeMap C ρ hρ x
  generalize nativeMap C ρ hρ x = q
  induction q using Quotient.inductionOn with
  | h p =>
    exact IndexTheory.Index.HopfRestriction.baseMap_projection
      (ContinuousMap.id (UnitSphere (Active ρ → ℂ))) (fun _ _ => rfl) p

theorem firstChernClass_eq_classifying_pullback :
    firstChernClass C =
      integralSingularCohomologyMap 2 (classifyingMap C ρ hρ)
        (OriginalHopfClassNaturality.projectiveClass (E := Active ρ → ℂ) (-1)) := by
  rw [firstChernClass_eq_original_euler C,
    OrbitLineGlobalThomNaturality.eulerClass_naturality
      (sphereMap C ρ) (sphereMap_equivariant C ρ) (continuous_sphereMap C ρ hρ) (-1)]
  rw [OriginalHopfClassNaturality.projectiveClass,
    OriginalHopfConstructedClass.integralClass_eq_pullback]
  rw [← LinearMap.comp_apply,← integralSingularCohomologyMap_comp]
  rw [← LinearMap.comp_apply,← integralSingularCohomologyMap_comp,native_base_square]
  rfl

end IndexTheory.Index.Spin4.DeterminantClassifyingClass4
#lint- only unusedArguments simpNF checkType synTaut
