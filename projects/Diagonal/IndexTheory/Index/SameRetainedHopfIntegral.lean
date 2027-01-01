import IndexTheory.Index.OriginalHopfClassNaturality
import IndexTheory.Index.NativePullbackIntegralClass
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SameRetainedHopfIntegral
open Set Topology Bundle OrbitPrincipalFiber DifferentialGeometry.Topology
open IndexTheory.Donaldson.ComplexProjectiveLink (UnitSphere)
variable {W X I : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  [TopologicalSpace X] [MulAction Circle X] [IsCancelSMul Circle X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]
  [CompactSpace (QuotientBase (X := X))] [TopologicalSpace I]
  (h : C(UnitSphere W,X)) (heq : ∀ (z : Circle) x, h (z • x)=z • h x)

/-- The literal pulled-line class on the GIVEN retained base restricts to the
fixed original Hopf class, when the GIVEN boundary map satisfies the actual
base identity. No new retained base, radius, or boundary identification is chosen. -/
theorem class_restriction (n : ℤ) (f : C(I,QuotientBase (X := X)))
    (b : C(Projectivization ℂ W,I))
    (hb : f.comp b=OriginalHopfConstructedClass.baseMap h heq) :
    integralSingularCohomologyMap 2 b (NativePullbackIntegralClass.integralClass n f)=
      OriginalHopfClassNaturality.projectiveClass (E := W) n := by
  rw [NativePullbackIntegralClass.integralClass_eq_pullback,← LinearMap.comp_apply,
    ← integralSingularCohomologyMap_comp,hb]
  exact OriginalHopfClassNaturality.retained_class_pullback h heq n

/-- Restriction along the SAME whole-boundary homeomorphism and SAME eQ.
The class on I is the genuine zero-section class of exactly (eQ.symm)*Line n. -/
theorem whole_boundary_class (n : ℤ) (eQ : QuotientBase (X := X) ≃ₜ I)
    (A : Set I) (eB : Projectivization ℂ W ≃ₜ A)
    (hbase : ∀ q, (eB q).val=eQ (HopfRestriction.baseMap h heq q)) :
    integralSingularCohomologyMap 2 (toContinuousMap eB)
      (integralSingularCohomologyMap 2 (singularSubspaceInclusion A)
        (NativePullbackIntegralClass.integralClass n (toContinuousMap eQ.symm)))=
      OriginalHopfClassNaturality.projectiveClass (E := W) n := by
  rw [← LinearMap.comp_apply,← integralSingularCohomologyMap_comp]
  apply class_restriction h heq n
  apply ContinuousMap.ext
  intro q
  change eQ.symm (eB q).val=HopfRestriction.baseMap h heq q
  rw [hbase,Homeomorph.symm_apply_apply]

end IndexTheory.Index.SameRetainedHopfIntegral
#lint- only unusedArguments simpNF checkType synTaut
