import IndexTheory.Index.PhysicalSliceQuotientAtlas
import IndexTheory.Index.FinitePhysicalSliceCover
import IndexTheory.Index.InvariantQuotientEmbedding
import Mathlib.Tactic

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.RetainedPhysicalQuotient
open Set Topology
variable {P E : Type*} [NormedAddCommGroup P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The actual retained set as a subset of the original ambient product. -/
def ambientRetained {S : Set (P × E)} (T : Set S) : Set (P × E) := Subtype.val '' T

omit [NormedAddCommGroup P] [NormedAddCommGroup E] [NormedSpace ℂ E] in
private theorem ambientRetained_subset {S : Set (P × E)} (T : Set S) :
    ambientRetained T ⊆ S := by
  rintro x ⟨y,_,rfl⟩
  exact y.property

/-- The literal inclusion of the same retained set into the original solution set. -/
def retainedInclusion {S : Set (P × E)} (T : Set S) (x : ambientRetained T) : S :=
  ⟨x.val,ambientRetained_subset T x.property⟩

omit [NormedAddCommGroup P] [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem range_retainedInclusion {S : Set (P × E)} (T : Set S) :
    range (retainedInclusion T)=T := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨w,hw,he⟩ := y.property
    have hw' : w=retainedInclusion T y := Subtype.ext he
    simpa only [← hw'] using hw
  · intro hx
    refine ⟨⟨x.val,⟨x,hx,rfl⟩⟩,?_⟩
    rfl

omit [NormedSpace ℂ E] in
theorem continuous_retainedInclusion {S : Set (P × E)} (T : Set S) :
    Continuous (retainedInclusion T) := continuous_subtype_val.subtype_mk _

omit [NormedAddCommGroup P] [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem injective_retainedInclusion {S : Set (P × E)} (T : Set S) :
    Function.Injective (retainedInclusion T) := by
  intro x y h
  exact Subtype.ext (congrArg (fun x : S => x.val) h)

omit [NormedAddCommGroup P] in
private theorem shift_one (u : E) (x : P × E) : UniversalCircle4.shiftCircle u 1 x=x := by
  apply Prod.ext
  · rfl
  · simp [UniversalCircle4.shiftCircle]
omit [NormedAddCommGroup P] in
private theorem shift_mul (u : E) (z t : Circle) (x : P × E) :
    UniversalCircle4.shiftCircle u (z*t) x=
      UniversalCircle4.shiftCircle u z (UniversalCircle4.shiftCircle u t x) := by
  apply Prod.ext
  · rfl
  · simp only [UniversalCircle4.shiftCircle,Circle.coe_mul,mul_smul]
    congr 1
    congr 1
    abel

/-- Literal physical shifted action restricted to an actual invariant ambient set. -/
abbrev physicalAction (S : Set (P × E)) (u : E)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S) : MulAction Circle S :=
  CompactCircleSolutionQuotient.invariantSetAction S (UniversalCircle4.shiftCircle u)
    (shift_one u) (shift_mul u) hS

/-- Continuity is derived from the actual physical action formula. -/
theorem continuous_actual_action (S : Set (P × E)) (u : E) (a : MulAction Circle S)
    (ha : ∀ (z : Circle) (x : S),
      (@SMul.smul Circle S a.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val) :
    @ContinuousSMul Circle S a.toSMul _ _ := by
  let := a
  constructor
  apply Continuous.subtype_mk
  have hc : Continuous (fun p : Circle × S => UniversalCircle4.shiftCircle u p.1 p.2.val) := by
    dsimp [UniversalCircle4.shiftCircle]
    fun_prop
  exact hc.congr (fun p => (ha p.1 p.2).symm)

omit [NormedAddCommGroup P] in
theorem ambientRetained_invariant (S : Set (P × E)) (u : E)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S)
    (a : MulAction Circle S)
    (ha : ∀ (z : Circle) (x : S),
      (@SMul.smul Circle S a.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val)
    (T : Set S) (hT : ∀ (z : Circle) x, @SMul.smul Circle S a.toSMul z x ∈ T ↔ x ∈ T) :
    ∀ z x, UniversalCircle4.shiftCircle u z x ∈ ambientRetained T ↔ x ∈ ambientRetained T := by
  let := a
  intro z x
  constructor
  · rintro ⟨y,hy,he⟩
    have hx : x ∈ S := (hS z x).mp (he ▸ y.property)
    let v : S := ⟨x,hx⟩
    have hv : z • v=y := Subtype.ext ((ha z v).trans he.symm)
    refine ⟨v,(hT z v).mp ?_,rfl⟩
    change z • v ∈ T
    rw [hv]
    exact hy
  · rintro ⟨y,hy,rfl⟩
    exact ⟨z • y,(hT z y).mpr hy,ha z y⟩

/-- The orbit quotient of the SAME retained set is homeomorphic to its literal
image in the original solution quotient. Compactness and the actual continuous
Circle action prove the topology; no comparison homeomorphism is assumed. -/
theorem exists_retained_quotient_homeomorph (S : Set (P × E)) (u : E)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S)
    (a : MulAction Circle S)
    (ha : ∀ (z : Circle) (x : S),
      (@SMul.smul Circle S a.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val)
    (T : Set S) (hT : ∀ (z : Circle) x, @SMul.smul Circle S a.toSMul z x ∈ T ↔ x ∈ T)
    (hcT : IsCompact T) :
    let aV := physicalAction (ambientRetained T) u (ambientRetained_invariant S u hS a ha T hT)
    ∃ e : UniversalCircleQuotient4.orbitQuotient aV ≃ₜ
      (@Quotient.mk S (@MulAction.orbitRel Circle S _ a) '' T),
      ∀ x : ambientRetained T,
        (e (@Quotient.mk _ (@MulAction.orbitRel Circle _ _ aV) x)).val=
          @Quotient.mk S (@MulAction.orbitRel Circle S _ a) (retainedInclusion T x) := by
  let := a
  let := continuous_actual_action S u a ha
  have hproper : ProperSMul Circle S := by
    constructor
    exact isProperMap_of_comp_of_t2 (continuous_smul.prodMk continuous_snd)
      continuous_snd isProperMap_snd_of_compactSpace
  let := hproper
  let aV := physicalAction (ambientRetained T) u (ambientRetained_invariant S u hS a ha T hT)
  let := aV
  let : CompactSpace (ambientRetained T) :=
    isCompact_iff_compactSpace.mp (hcT.image continuous_subtype_val)
  obtain ⟨j,hj,hrep,hrange⟩ := InvariantQuotientEmbedding.exists_closed_quotient_embedding
    (retainedInclusion T) (continuous_retainedInclusion T) (injective_retainedInclusion T)
    (fun z x => Subtype.ext (ha z (retainedInclusion T x)).symm)
  have hr : range j=Quotient.mk (MulAction.orbitRel Circle S) '' T := by
    rw [hrange,range_retainedInclusion]
  refine ⟨hj.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr),?_⟩
  intro x
  exact hrep x

end IndexTheory.Index.RetainedPhysicalQuotient
#lint- only unusedArguments simpNF synTaut
