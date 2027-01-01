import IndexTheory.Index.NonzeroPhysicalConfiguration

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.PhysicalNonzeroOrbitLocus
open Set Topology OrbitPrincipalFiber
variable {A E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The literal physically nonzero part of an invariant original subset. -/
def nonzero (S : Set (A × E)) (u : E) : Set (A × E) := {x | x ∈ S ∧ u+x.2≠0}

theorem invariant (S : Set (A × E)) (u : E)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S)
    (z : Circle) (x : A × E) :
    UniversalCircle4.shiftCircle u z x ∈ nonzero S u ↔ x ∈ nonzero S u := by
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [hS,NonzeroPhysicalConfiguration.shift_physical]
  simp only [ne_eq,smul_eq_zero,Circle.coe_ne_zero,false_or]

abbrev action (S : Set (A × E)) (u : E)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S) :
    MulAction Circle (nonzero S u) :=
  RetainedPhysicalQuotient.physicalAction (nonzero S u) u (invariant S u hS)

/-- Inclusion preserves the original configuration, not a chosen representative. -/
def inclusion (S : Set (A × E)) (u : E) (x : nonzero S u) : S := ⟨x.val,x.property.1⟩

theorem inclusion_equivariant (S : Set (A × E)) (u : E)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S)
    [MulAction Circle S]
    (ha : ∀ (z : Circle) (x : S), (z • x).val=UniversalCircle4.shiftCircle u z x.val)
    (z : Circle) (x : nonzero S u) :
    let := action S u hS
    inclusion S u (z • x)=z • inclusion S u x := by
  dsimp only
  apply Subtype.ext
  exact (ha z (inclusion S u x)).symm

variable [NormedAddCommGroup A]

omit [NormedSpace ℂ E] in
theorem inclusion_isOpenEmbedding (S : Set (A × E)) (u : E) :
    IsOpenEmbedding (inclusion S u) := by
  have he : IsEmbedding (inclusion S u) :=
    IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  refine ⟨he,?_⟩
  have hr : range (inclusion S u)={x:S | u+x.val.2≠0} := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩; exact y.property.2
    · intro hx; exact ⟨⟨x.val,x.property,hx⟩,rfl⟩
  rw [hr]
  exact isOpen_ne.preimage (show Continuous (fun x:S => u+x.val.2) by fun_prop)

variable (S : Set (A × E)) (u : E)
  (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S)
  [MulAction Circle S]
  (ha : ∀ (z : Circle) (x : S), (z • x).val=UniversalCircle4.shiftCircle u z x.val)

/-- The exact original orbit image of the physically nonzero locus. -/
def imageLocus : Set (QuotientBase (X := S)) := projection '' {x:S | u+x.val.2≠0}

omit [NormedAddCommGroup A] in
theorem quotient_range :
    let := action S u hS
    range (OrbitLinePullback.baseMap (inclusion S u) (inclusion_equivariant S u hS ha))=
      imageLocus S u := by
  dsimp only
  let := action S u hS
  rw [OrbitQuotientEmbedding.range_baseMap]
  apply congrArg (fun T : Set S => projection '' T)
  ext x
  constructor
  · rintro ⟨y,rfl⟩; exact y.property.2
  · intro hx; exact ⟨⟨x.val,x.property,hx⟩,rfl⟩

/-- Open quotient embedding in the original orbit topology, without compactness
or regularity of the equations. -/
theorem quotient_isOpenEmbedding :
    let := action S u hS
    IsOpenEmbedding (OrbitLinePullback.baseMap (inclusion S u) (inclusion_equivariant S u hS ha)) := by
  let := action S u hS
  let := RetainedPhysicalQuotient.continuous_actual_action S u inferInstance ha
  exact OrbitQuotientEmbedding.isOpenEmbedding_baseMap (inclusion S u)
    (inclusion_equivariant S u hS ha) (inclusion_isOpenEmbedding S u)

/-- The quotient of the literal nonzero solution subset is the actual open
physical-nonzero locus of the full original quotient. -/
def quotientHomeomorph :
    let := action S u hS
    QuotientBase (X := nonzero S u) ≃ₜ imageLocus S u := by
  dsimp only
  let := action S u hS
  exact (quotient_isOpenEmbedding S u hS ha).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (quotient_range S u hS ha))

/-- The identification is exactly the original projection on every original
nonzero configuration, with no representative choice in its forward map. -/
theorem quotientHomeomorph_projection (x : nonzero S u) :
    let := action S u hS
    (quotientHomeomorph S u hS ha (projection x)).val=projection (inclusion S u x) := rfl

end IndexTheory.Index.PhysicalNonzeroOrbitLocus
#lint- only unusedArguments simpNF synTaut
