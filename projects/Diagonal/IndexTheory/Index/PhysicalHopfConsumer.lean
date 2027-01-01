import IndexTheory.Index.PhysicalWeightOneLine
import IndexTheory.Index.HopfRestrictionLinear

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.PhysicalHopfConsumer
open Set Topology Bundle
open OrbitPrincipalFiber OrbitAssociatedLine
open IndexTheory.Donaldson.ComplexProjectiveLink (UnitSphere)
open IndexTheory.Donaldson
variable {A E W : Type*} [NormedAddCommGroup A]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  (S : Set (A × E)) (u : E) [act : MulAction Circle S] [ContinuousSMul Circle S]
  (ha : ∀ (z : Circle) (x : S), (z • x).val=UniversalCircle4.shiftCircle u z x.val)
  (hn : ∀ x : S, u+x.val.2≠0)
  (h : C(UnitSphere W,S))
  (hmap : ∀ (z : Circle) x, (h (z • x)).val=UniversalCircle4.shiftCircle u z (h x).val)

/-- Actual physical equivariance yields an honest pullback identification with
weight-one dual Hopf. All principal, freeness and local-triviality premises
are discharged from original physical spinors; only the actual sphere map
remains as geometric input to be supplied by the SAME graph witness. -/
theorem export_restriction :
    let heq : ∀ (z : Circle) x, h (z • x)=z • h x :=
      fun z x => Subtype.ext ((hmap z x).trans (ha z (h x)).symm)
    let : IsCancelSMul Circle S := PhysicalPrincipalBundle.freeAction S u ha hn
    let : FiberBundle Circle (Fiber (X := S)) := PhysicalPrincipalBundle.fiberBundle S u ha hn
    let : Bundle.IsPrincipalBundle (Fiber (X := S)) := PhysicalPrincipalBundle.principalBundle S u ha hn
    (∃ e : TotalSpace ℂ (ComplexHopfAtlas.AssociatedLine (E := W) 1) ≃ₜ
      TotalSpace ℂ ((HopfRestriction.baseMap h heq) *ᵖ (Line (X := S) 1)),
      BundleLinearHomeomorph.LinearOnFibers _ _ e) ∧
    (∀ q : Projectivization ℂ W, Nonempty (Line 1 (HopfRestriction.baseMap h heq q) ≃L[ℂ]
      ComplexHopfAtlas.AssociatedLine 1 q)) ∧
    (∀ x : UnitSphere W, HopfRestriction.baseMap h heq (ComplexProjectiveLink.projection x)=projection (h x)) := by
  let heq : ∀ (z : Circle) x, h (z • x)=z • h x :=
    fun z x => Subtype.ext ((hmap z x).trans (ha z (h x)).symm)
  let : IsCancelSMul Circle S := PhysicalPrincipalBundle.freeAction S u ha hn
  let : FiberBundle Circle (Fiber (X := S)) := PhysicalPrincipalBundle.fiberBundle S u ha hn
  let : Bundle.IsPrincipalBundle (Fiber (X := S)) := PhysicalPrincipalBundle.principalBundle S u ha hn
  exact ⟨⟨HopfRestriction.pullbackHomeomorph h heq 1,HopfRestrictionLinear.pullback_linear h heq 1⟩,
    fun q => ⟨HopfRestriction.linePullback h heq 1 q⟩,HopfRestriction.baseMap_projection h heq⟩

end IndexTheory.Index.PhysicalHopfConsumer
#lint- only unusedArguments simpNF synTaut
