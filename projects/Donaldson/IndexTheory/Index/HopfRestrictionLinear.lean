import IndexTheory.Index.HopfRestriction
import IndexTheory.Index.BundleLinearHomeomorph
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.HopfRestrictionLinear
open Bundle OrbitPrincipalFiber OrbitAssociatedLine BundleLinearHomeomorph
open IndexTheory.Donaldson.ComplexProjectiveLink (UnitSphere)
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [MulAction Circle Y] [IsCancelSMul Circle Y]
  [FiberBundle Circle (Fiber (X := Y))] [Bundle.IsPrincipalBundle (Fiber (X := Y))]
  (h : C(UnitSphere E,Y)) (heq : ∀ (z : Circle) x, h (z • x)=z • h x)

/-- The actual Hopf pullback homeomorphism is complex-linear on every actual
fiber, with the SAME base point and exact evaluation-defined fiber map. -/
theorem pullback_linear (n : ℤ) :
    LinearOnFibers _ _ (HopfRestriction.pullbackHomeomorph h heq n) := by
  intro q
  exact ⟨(HopfRestriction.linePullback h heq n q).symm,fun _ => rfl⟩
end IndexTheory.Index.HopfRestrictionLinear
#lint- only unusedArguments simpNF synTaut
