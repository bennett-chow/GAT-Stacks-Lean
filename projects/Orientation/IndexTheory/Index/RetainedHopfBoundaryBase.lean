import IndexTheory.Index.HopfRestriction
import IndexTheory.Index.RetainedPhysicalQuotient
import IndexTheory.Index.OrbitExcisionFrontier

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.RetainedHopfBoundaryBase
open Set Topology Bundle
open OrbitPrincipalFiber RetainedPhysicalQuotient
open IndexTheory.Donaldson
open ComplexProjectiveLink (UnitSphere)
variable {A E : Type*} [NormedAddCommGroup A] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The ORIGINAL retained quotient comparison takes the entire upstairs
frontier image to the entire ambient original quotient frontier. -/
theorem entire_frontier_image
    (S₀ : Set (A × E)) (u : E)
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S₀ ↔ x ∈ S₀)
    (T : Set S₀) (hcT : IsCompact T)
    (hT : let a := physicalAction S₀ u hs
      ∀ (z : Circle) x, @SMul.smul Circle S₀ a.toSMul z x ∈ T ↔ x ∈ T) :
    let a₀ := physicalAction S₀ u hs
    let hS := ambientRetained_invariant S₀ u hs a₀ (fun _ _ => rfl) T hT
    let a := physicalAction (ambientRetained T) u hS
    let I := @Quotient.mk _ (@MulAction.orbitRel Circle S₀ _ a₀) '' T
    ∀ eQ : @Quotient (ambientRetained T) (@MulAction.orbitRel Circle _ _ a) ≃ₜ I,
      (∀ x : ambientRetained T, (eQ (@Quotient.mk _ (@MulAction.orbitRel Circle _ _ a) x)).val=
        @Quotient.mk S₀ (@MulAction.orbitRel Circle _ _ a₀) (retainedInclusion T x)) →
      eQ '' (@Quotient.mk _ (@MulAction.orbitRel Circle _ _ a) ''
        {x : ambientRetained T | retainedInclusion T x ∈ frontier T})=
          {y : I | y.val ∈ frontier I} := by
  dsimp only
  intro eQ hrep
  let a₀ := physicalAction S₀ u hs
  let : MulAction Circle S₀ := a₀
  let : ContinuousSMul Circle S₀ := continuous_actual_action S₀ u a₀ (fun _ _ => rfl)
  let hS := ambientRetained_invariant S₀ u hs a₀ (fun _ _ => rfl) T hT
  let a := physicalAction (ambientRetained T) u hS
  ext y
  constructor
  · rintro ⟨q,⟨x,hx,rfl⟩,rfl⟩
    change (eQ ⟦x⟧).val ∈ frontier _
    rw [hrep,← OrbitExcisionFrontier.image_frontier_invariant T hT]
    exact ⟨retainedInclusion T x,hx,rfl⟩
  · intro hy
    rw [← OrbitExcisionFrontier.image_frontier_invariant T hT] at hy
    obtain ⟨x,hx,hqx⟩ := hy
    have hxT : x ∈ T := hcT.isClosed.frontier_subset hx
    let xS : ambientRetained T := ⟨x.val,⟨x,hxT,rfl⟩⟩
    refine ⟨@Quotient.mk _ (@MulAction.orbitRel Circle _ _ a) xS,⟨xS,hx,rfl⟩,?_⟩
    apply Subtype.ext
    rw [hrep]
    exact hqx

section Projective
variable {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  [TopologicalSpace Y] [T2Space Y] [MulAction Circle Y] [ContinuousSMul Circle Y]
  (h : C(UnitSphere W,Y)) (hinj : Function.Injective h)
  (heq : ∀ (z : Circle) x, h (z • x)=z • h x)

include hinj in
/-- The projective map induced by the actual equivariant sphere injection is
a closed embedding; compactness and quotient separation are derived here. -/
theorem projective_embedding : IsClosedEmbedding (HopfRestriction.baseMap h heq) := by
  let : CompactSpace (UnitSphere W) := isCompact_iff_compactSpace.mp (isCompact_sphere (0:W) 1)
  let : ProperSMul Circle Y := ⟨isProperMap_of_comp_of_t2 (continuous_smul.prodMk continuous_snd)
    continuous_snd isProperMap_snd_of_compactSpace⟩
  obtain ⟨j,hj,hrep,_⟩ := InvariantQuotientEmbedding.exists_closed_quotient_embedding h h.continuous hinj heq
  have hj' : j=AssociatedEquivariantMap.baseMap h heq := by
    funext q
    induction q using Quotient.inductionOn with | _ x => exact hrep x
  have hh : HopfRestriction.baseMap h heq=j ∘ ComplexProjectiveLink.quotientHomeomorph.symm := by
    rw [hj']
    rfl
  rw [hh]
  exact hj.comp ComplexProjectiveLink.quotientHomeomorph.symm.isClosedEmbedding

omit [FiniteDimensional ℂ W] [T2Space Y] [ContinuousSMul Circle Y] in
theorem range_baseMap : range (HopfRestriction.baseMap h heq)=projection '' range h := by
  ext q
  constructor
  · rintro ⟨p,rfl⟩
    let v := ComplexHopfAtlas.sphereRep p
    refine ⟨h v,⟨v,rfl⟩,?_⟩
    rw [← HopfRestriction.baseMap_projection h heq,ComplexHopfAtlas.projection_sphereRep]
  · rintro ⟨y,⟨v,rfl⟩,rfl⟩
    exact ⟨ComplexProjectiveLink.projection v,HopfRestriction.baseMap_projection h heq v⟩
end Projective

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- The SAME sphere map constructs a projective homeomorphism onto the ENTIRE
original retained boundary. Its base map is the one used by HopfRestriction;
no agreement with a previously arbitrary projective homeomorphism is assumed. -/
theorem exists_boundary_base
    (S₀ : Set (A × E)) (u : E)
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S₀ ↔ x ∈ S₀)
    (T : Set S₀) (hcT : IsCompact T)
    (hT : let a := physicalAction S₀ u hs
      ∀ (z : Circle) x, @SMul.smul Circle S₀ a.toSMul z x ∈ T ↔ x ∈ T)
    (h : C(UnitSphere W,ambientRetained T)) (hinj : Function.Injective h)
    (hmap : ∀ (z : Circle) x, (h (z • x)).val=UniversalCircle4.shiftCircle u z (h x).val)
    (hrange : range h={x : ambientRetained T | retainedInclusion T x ∈ frontier T}) :
    let a₀ := physicalAction S₀ u hs
    let hS := ambientRetained_invariant S₀ u hs a₀ (fun _ _ => rfl) T hT
    let a := physicalAction (ambientRetained T) u hS
    let I := @Quotient.mk _ (@MulAction.orbitRel Circle S₀ _ a₀) '' T
    let heq : ∀ (z : Circle) x, h (z • x)=@SMul.smul Circle _ a.toSMul z (h x) :=
      fun z x => Subtype.ext (hmap z x)
    ∃ eQ : @Quotient (ambientRetained T) (@MulAction.orbitRel Circle _ _ a) ≃ₜ I,
      (∀ x : ambientRetained T, (eQ (@Quotient.mk _ (@MulAction.orbitRel Circle _ _ a) x)).val=
        @Quotient.mk S₀ (@MulAction.orbitRel Circle _ _ a₀) (retainedInclusion T x)) ∧
      ∃ eB : Projectivization ℂ W ≃ₜ {y : I | y.val ∈ frontier I},
        ∀ q, (eB q).val=eQ (@HopfRestriction.baseMap W (ambientRetained T) _ _ _ a h heq q) := by
  dsimp only
  let a₀ := physicalAction S₀ u hs
  let : MulAction Circle S₀ := a₀
  let hS := ambientRetained_invariant S₀ u hs a₀ (fun _ _ => rfl) T hT
  let a := physicalAction (ambientRetained T) u hS
  let : MulAction Circle (ambientRetained T) := a
  let : ContinuousSMul Circle (ambientRetained T) := continuous_actual_action _ u a (fun _ _ => rfl)
  let heq : ∀ (z : Circle) x, h (z • x)=z • h x := fun z x => Subtype.ext (hmap z x)
  obtain ⟨eQ,hrep⟩ := exists_retained_quotient_homeomorph S₀ u hs a₀ (fun _ _ => rfl) T hT hcT
  have hemb := eQ.isClosedEmbedding.comp (projective_embedding h hinj heq)
  have hr : range (eQ ∘ HopfRestriction.baseMap h heq)={y | y.val ∈ frontier (@Quotient.mk S₀ (@MulAction.orbitRel Circle S₀ _ a₀) '' T)} := by
    rw [range_comp,range_baseMap h heq,hrange]
    exact entire_frontier_image S₀ u hs T hcT hT eQ hrep
  refine ⟨eQ,hrep,hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr),?_⟩
  intro q
  rfl

end IndexTheory.Index.RetainedHopfBoundaryBase
#lint- only unusedArguments simpNF synTaut
