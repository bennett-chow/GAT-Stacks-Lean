import IndexTheory.Index.OrbitAssociatedQuotientTopology

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.HopfAssociatedQuotient
open Set Topology Bundle
open IndexTheory.Donaldson.ComplexProjectiveLink IndexTheory.Donaldson.ComplexHopfAtlas
open OrbitAssociatedQuotient (Pair AssociatedQuotient)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The actual accepted Hopf associated line, with its native PC/GC topology,
is exactly the diagonal sphere-times-complex quotient. -/
def classOf (n : ℤ) (p : Pair (UnitSphere E) n) : TotalSpace ℂ (AssociatedLine (E := E) n) :=
  ⟨projection p.1,(associatedLineEval n _ ⟨p.1,rfl⟩).symm p.2⟩

theorem classOf_fiber (n : ℤ) (q : Projectivization ℂ E) (x : Fiber q) (a : ℂ) :
    classOf n (x.val,a)=⟨q,(associatedLineEval n q x).symm a⟩ := by
  rcases x with ⟨x,hx⟩
  subst q
  rfl

theorem classOf_smul (n : ℤ) (z : Circle) (p : Pair (UnitSphere E) n) :
    classOf n (z • p)=classOf n p := by
  let x : Fiber (projection p.1) := ⟨p.1,rfl⟩
  change classOf n ((z • x).val,(z:ℂ)^n*p.2)=classOf n (x.val,p.2)
  rw [classOf_fiber,classOf_fiber]
  congr 1
  exact MulActionHom.evalEquiv_symm_smul (circleCharacter n).toRepresentation x z p.2

/-- Equality of associated points is exactly the genuine diagonal orbit relation. -/
theorem classOf_eq_iff (n : ℤ) (p t : Pair (UnitSphere E) n) :
    classOf n p=classOf n t ↔ ∃ z : Circle, z • p=t := by
  constructor
  · intro h
    have hb : projection t.1=projection p.1 := (congrArg TotalSpace.proj h).symm
    let x : Fiber (projection p.1) := ⟨p.1,rfl⟩
    let y : Fiber (projection p.1) := ⟨t.1,hb⟩
    have hv : (associatedLineEval n _ x).symm p.2=(associatedLineEval n _ y).symm t.2 := by
      apply TotalSpace.mk_injective (F := ℂ) (projection p.1)
      rw [← classOf_fiber,← classOf_fiber]
      exact h
    obtain ⟨z,hz,ha⟩ := (MulActionHom.evalEquiv_symm_eq_iff_exists_smul
      (circleCharacter n).toRepresentation x y p.2 t.2).mp hv
    exact ⟨z,Prod.ext (congrArg Subtype.val hz).symm ha.symm⟩
  · rintro ⟨z,rfl⟩
    exact (classOf_smul n z p).symm

def quotientMap (n : ℤ) : AssociatedQuotient (X := UnitSphere E) n → TotalSpace ℂ (AssociatedLine (E := E) n) :=
  Quotient.lift (classOf n) (by rintro p t ⟨z,hz⟩; exact ((classOf_eq_iff n t p).mpr ⟨z,hz⟩).symm)

@[simp] theorem quotientMap_mk (n : ℤ) (p : Pair (UnitSphere E) n) :
    quotientMap n (Quotient.mk _ p)=classOf n p := rfl

theorem quotientMap_bijective (n : ℤ) : Function.Bijective (quotientMap (E := E) n) := by
  constructor
  · intro p t
    induction p using Quotient.inductionOn with | _ p =>
      induction t using Quotient.inductionOn with | _ t =>
        intro h
        exact Quotient.sound ((classOf_eq_iff n t p).mp h.symm)
  · rintro ⟨q,f⟩
    let x : Fiber q := ⟨sphereRep q,projection_sphereRep q⟩
    refine ⟨Quotient.mk _ (show Pair (UnitSphere E) n from (x.val,f x)),?_⟩
    change classOf n (x.val,f x)=_
    rw [classOf_fiber]
    congr 1
    exact (associatedLineEval n q x).symm_apply_apply f

/-- An exact equivalence between the actual associated quotient and the PC/GC
associated-line total carrier. Topological compatibility is proved separately. -/
def quotientEquiv (n : ℤ) : AssociatedQuotient (X := UnitSphere E) n ≃ TotalSpace ℂ (AssociatedLine (E := E) n) :=
  Equiv.ofBijective (quotientMap n) (quotientMap_bijective n)


def lineTrivialization (n : ℤ) (e : Bundle.Trivialization Circle (π Circle (Fiber (E := E))))
    [MemTrivializationAtlas e] : Bundle.Trivialization ℂ (π ℂ (AssociatedLine (E := E) n)) :=
  (circleCharacter n).toRepresentation.associatedTrivialization (continuous_character_action n) e

/-- Exact local coordinates of a diagonal orbit representative. -/
theorem classOf_chart (n : ℤ) (e : Bundle.Trivialization Circle (π Circle (Fiber (E := E))))
    [MemTrivializationAtlas e] (p : Pair (UnitSphere E) n) (hp : projection p.1 ∈ e.baseSet) :
    lineTrivialization n e (classOf n p)=
      (projection p.1,((((e (totalHomeomorph.symm p.1)).2)⁻¹:Circle):ℂ)^n*p.2) := by
  apply Prod.ext
  · rfl
  · change (((e.principalSection (projection p.1) /ₛ (⟨p.1,rfl⟩:Fiber (projection p.1)) : Circle):ℂ)^n)*p.2 = _
    rw [← inv_sdiv_eq_sdiv_rev,e.sdiv_principalSection hp]
    rfl

theorem continuous_classOf (n : ℤ) : Continuous (classOf (E := E) n) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let e := trivializationAt Circle (Fiber (E := E)) (projection p.1)
  have hp : projection p.1 ∈ e.baseSet := mem_baseSet_trivializationAt Circle (Fiber (E := E)) _
  have hproj : Continuous (fun t : Pair (UnitSphere E) n => projection t.1) := continuous_projection.comp continuous_fst
  apply (lineTrivialization n e).continuousAt_of_comp_left (f := classOf n) (x := p) hproj.continuousAt hp
  have het : ContinuousAt (fun t : Pair (UnitSphere E) n => e (totalHomeomorph.symm t.1)) p :=
    (e.continuousAt (e.mem_source.mpr hp)).comp
      (totalHomeomorph.continuous_symm.continuousAt.comp continuous_fst.continuousAt)
  have hcoord := ((continuous_subtype_val.continuousAt.comp het.snd.inv).zpow₀ n
    (Or.inl (Circle.coe_ne_zero _))).mul (continuous_snd.continuousAt (x := p))
  apply (hproj.continuousAt.prodMk hcoord).congr_of_eventuallyEq
  have hnear := hproj.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hp)
  filter_upwards [hnear] with t ht
  exact classOf_chart n e t ht

theorem continuous_quotientMap (n : ℤ) : Continuous (quotientMap (E := E) n) :=
  (continuous_classOf n).quotient_lift _

/-- The inverse in one genuine principal chart chooses its actual original
section and the associated complex coordinate. -/
theorem inverse_on_chart (n : ℤ) (e : Bundle.Trivialization Circle (π Circle (Fiber (E := E))))
    [MemTrivializationAtlas e] (z : TotalSpace ℂ (AssociatedLine (E := E) n)) :
    (quotientEquiv n).symm z=
      Quotient.mk _ (show Pair (UnitSphere E) n from ((e.principalSection z.proj).val,
        (lineTrivialization n e z).2)) := by
  apply (quotientEquiv n).injective
  rw [Equiv.apply_symm_apply]
  change z=classOf n ((e.principalSection z.proj).val,z.snd (e.principalSection z.proj))
  rw [classOf_fiber]
  change (⟨z.proj,z.snd⟩:TotalSpace ℂ (AssociatedLine n))=_
  apply congrArg (TotalSpace.mk z.proj)
  exact ((associatedLineEval n z.proj (e.principalSection z.proj)).symm_apply_apply z.snd).symm

theorem continuous_inverse (n : ℤ) : Continuous (quotientEquiv (E := E) n).symm := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let e := trivializationAt Circle (Fiber (E := E)) z.proj
  have hz : z.proj ∈ e.baseSet := mem_baseSet_trivializationAt Circle (Fiber (E := E)) _
  have hsec : ContinuousAt (fun q => (e.principalSection q).val) z.proj :=
    totalHomeomorph.continuous.continuousAt.comp
      (e.continuousOn_principalSection.continuousAt (e.open_baseSet.mem_nhds hz))
  have hzproj : ContinuousAt (π ℂ (AssociatedLine (E := E) n)) z :=
    (FiberBundle.continuous_proj (F := ℂ) (E := AssociatedLine (E := E) n)).continuousAt
  have hcoord : ContinuousAt (fun t => (lineTrivialization n e t).2) z :=
    ((lineTrivialization n e).continuousAt
      ((lineTrivialization n e).mem_source.mpr hz)).snd
  have hp : ContinuousAt (fun t => (show Pair (UnitSphere E) n from ((e.principalSection t.proj).val,
      (lineTrivialization n e t).2))) z :=
    (hsec.comp hzproj).prodMk hcoord
  have h : ContinuousAt (fun t => (Quotient.mk _ (show Pair (UnitSphere E) n from
      ((e.principalSection t.proj).val,(lineTrivialization n e t).2)) :
        AssociatedQuotient (X := UnitSphere E) n)) z := continuous_quot_mk.continuousAt.comp hp
  exact h.congr (Filter.Eventually.of_forall (fun t => (inverse_on_chart n e t).symm))

/-- The original diagonal associated quotient and the PC/GC line-bundle total
space have exactly the same topology, not merely equivalent point carriers. -/
def quotientHomeomorph (n : ℤ) : AssociatedQuotient (X := UnitSphere E) n ≃ₜ TotalSpace ℂ (AssociatedLine (E := E) n) where
  toEquiv := quotientEquiv n
  continuous_toFun := continuous_quotientMap n
  continuous_invFun := continuous_inverse n

@[simp] theorem quotientHomeomorph_mk (n : ℤ) (p : Pair (UnitSphere E) n) :
    quotientHomeomorph n (Quotient.mk _ p)=classOf n p := rfl

end IndexTheory.Index.HopfAssociatedQuotient
#lint- only unusedArguments simpNF synTaut
