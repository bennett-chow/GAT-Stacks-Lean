import IndexTheory.Index.RetainedHopfBoundaryBase
import IndexTheory.Index.PhysicalHopfConsumer
import IndexTheory.Index.LinearPullbackComposition

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.RetainedHopfLine
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine RetainedPhysicalQuotient
open IndexTheory.Donaldson
open ComplexProjectiveLink (UnitSphere)
variable {A E W : Type*} [NormedAddCommGroup A]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- Source-bound line-extension output on the exact original retained image. -/
def Witness
    (S₀ : Set (A × E)) (u : E)
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S₀ ↔ x ∈ S₀)
    (T : Set S₀)
    (hT : let a := physicalAction S₀ u hs
      ∀ (z : Circle) x, @SMul.smul Circle S₀ a.toSMul z x ∈ T ↔ x ∈ T)
    (hn : ∀ x ∈ T, u+x.val.2≠0)
    (h : C(UnitSphere W,ambientRetained T))
    (hmap : ∀ (z : Circle) x, (h (z • x)).val=UniversalCircle4.shiftCircle u z (h x).val) : Prop :=
    let a₀ := physicalAction S₀ u hs
    let hS := ambientRetained_invariant S₀ u hs a₀ (fun _ _ => rfl) T hT
    let a := physicalAction (ambientRetained T) u hS
    let : MulAction Circle (ambientRetained T) := a
    let : ContinuousSMul Circle (ambientRetained T) := continuous_actual_action _ u a (fun _ _ => rfl)
    let hnS : ∀ x : ambientRetained T, u+x.val.2≠0 :=
      by
        intro x
        obtain ⟨y,hy,hyx⟩ := x.property
        rw [← hyx]
        exact hn y hy
    let : IsCancelSMul Circle (ambientRetained T) := PhysicalPrincipalBundle.freeAction _ u (fun _ _ => rfl) hnS
    let : FiberBundle Circle (Fiber (X := ambientRetained T)) := PhysicalPrincipalBundle.fiberBundle _ u (fun _ _ => rfl) hnS
    let : Bundle.IsPrincipalBundle (Fiber (X := ambientRetained T)) := PhysicalPrincipalBundle.principalBundle _ u (fun _ _ => rfl) hnS
    let I := @Quotient.mk _ (@MulAction.orbitRel Circle S₀ _ a₀) '' T
    ∃ eQ : QuotientBase (X := ambientRetained T) ≃ₜ I,
      (∀ x : ambientRetained T, (eQ (projection x)).val=
        @Quotient.mk S₀ (@MulAction.orbitRel Circle _ _ a₀) (retainedInclusion T x)) ∧
      ∃ eB : Projectivization ℂ W ≃ₜ {y : I | y.val ∈ frontier I},
      let L := (eQ.symm : I → QuotientBase (X := ambientRetained T)) *ᵖ (Line (X := ambientRetained T) 1)
      VectorBundle ℂ ℂ L ∧ (∀ y, Module.finrank ℂ (L y)=1) ∧
      (∀ q, Nonempty (L (eB q).val ≃L[ℂ] ComplexHopfAtlas.AssociatedLine 1 q)) ∧
      (∃ eL : TotalSpace ℂ (ComplexHopfAtlas.AssociatedLine (E := W) 1) ≃ₜ
        TotalSpace ℂ ((fun q => (eB q).val) *ᵖ L),
        BundleLinearHomeomorph.LinearOnFibers _ _ eL) ∧
      (∀ q, (eB q).val=eQ (HopfRestriction.baseMap h (fun z x => Subtype.ext (hmap z x)) q))

/-- The literal original retained image carries a genuine complex line whose
restriction to its ENTIRE frontier is the weight-one dual Hopf line, along the
projective homeomorphism induced by the actual equivariant sphere map. -/
theorem exists_extension
    (S₀ : Set (A × E)) (u : E)
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S₀ ↔ x ∈ S₀)
    (T : Set S₀) (hcT : IsCompact T)
    (hT : let a := physicalAction S₀ u hs
      ∀ (z : Circle) x, @SMul.smul Circle S₀ a.toSMul z x ∈ T ↔ x ∈ T)
    (hn : ∀ x ∈ T, u+x.val.2≠0)
    (h : C(UnitSphere W,ambientRetained T)) (hinj : Function.Injective h)
    (hmap : ∀ (z : Circle) x, (h (z • x)).val=UniversalCircle4.shiftCircle u z (h x).val)
    (hrange : range h={x : ambientRetained T | retainedInclusion T x ∈ frontier T}) :
    Witness S₀ u hs T hT hn h hmap := by
  unfold Witness
  dsimp only
  let a₀ := physicalAction S₀ u hs
  let hS := ambientRetained_invariant S₀ u hs a₀ (fun _ _ => rfl) T hT
  let a := physicalAction (ambientRetained T) u hS
  let : MulAction Circle (ambientRetained T) := a
  let : ContinuousSMul Circle (ambientRetained T) := continuous_actual_action _ u a (fun _ _ => rfl)
  have hnS (x : ambientRetained T) : u+x.val.2≠0 := by
    obtain ⟨y,hy,hyx⟩ := x.property
    rw [← hyx]
    exact hn y hy
  let : IsCancelSMul Circle (ambientRetained T) := PhysicalPrincipalBundle.freeAction _ u (fun _ _ => rfl) hnS
  let : FiberBundle Circle (Fiber (X := ambientRetained T)) := PhysicalPrincipalBundle.fiberBundle _ u (fun _ _ => rfl) hnS
  let : Bundle.IsPrincipalBundle (Fiber (X := ambientRetained T)) := PhysicalPrincipalBundle.principalBundle _ u (fun _ _ => rfl) hnS
  let heq : ∀ (z : Circle) x, h (z • x)=z • h x := fun z x => Subtype.ext (hmap z x)
  obtain ⟨⟨eHopf,heHopf⟩,hFiber,_⟩ := PhysicalHopfConsumer.export_restriction
    (ambientRetained T) u (fun _ _ => rfl) hnS h hmap
  obtain ⟨eQ,hrep,eB,hbase⟩ := RetainedHopfBoundaryBase.exists_boundary_base S₀ u hs T hcT hT h hinj hmap hrange
  let I := @Quotient.mk _ (@MulAction.orbitRel Circle S₀ _ a₀) '' T
  let b : Projectivization ℂ W → I := fun q => (eB q).val
  have hb : Continuous b := continuous_subtype_val.comp eB.continuous
  have hc : (eQ.symm : I → QuotientBase (X := ambientRetained T)) ∘ b=HopfRestriction.baseMap h heq := by
    funext q
    change eQ.symm (eB q).val=HopfRestriction.baseMap h heq q
    rw [hbase,Homeomorph.symm_apply_apply]
  refine ⟨eQ,hrep,eB,?_,?_,?_,?_,hbase⟩
  · infer_instance
  · intro y
    exact finrank_line 1 (eQ.symm y)
  · intro q
    change Nonempty (Line 1 (eQ.symm (eB q).val) ≃L[ℂ] ComplexHopfAtlas.AssociatedLine 1 q)
    rw [hbase,Homeomorph.symm_apply_apply]
    exact hFiber q
  · refine ⟨eHopf.trans
      ((BundlePullbackComposition.congr (Line (X := ambientRetained T) 1) _ _ hc).symm.trans
        (BundlePullbackComposition.flatten (Line (X := ambientRetained T) 1) eQ.symm b hb).symm),?_⟩
    exact BundleLinearHomeomorph.trans _ _ heHopf
      (BundleLinearHomeomorph.trans _ _
        (BundleLinearHomeomorph.symm _ (LinearPullbackComposition.congr_linear _ _ _ hc))
        (BundleLinearHomeomorph.symm _ (LinearPullbackComposition.flatten_linear _ _ _ hb)))

end IndexTheory.Index.RetainedHopfLine
#lint- only unusedArguments simpNF synTaut
