import IndexTheory.Index.PhysicalPhaseTrivialization
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.PhysicalPhaseTransition
open Set Topology CirclePhaseSlice PhysicalPhaseTrivialization
open scoped ContDiff
variable {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Ambient formula for the actual change to a positive physical phase slice. -/
def normalize (u : E) (ℓ : E →L[ℂ] ℂ) (x : P × E) : P × E :=
  (x.1,normalizeScalar ℓ (u+x.2)-u)
omit [NormedSpace ℂ E] in
private theorem physical_sub (u v : E) : u+(v-u)=v := by abel

/-- This normalization is the genuine physical circle action by the inverse phase. -/
theorem normalize_eq_shift (u : E) (ℓ : E →L[ℂ] ℂ) {x : P × E}
    (hx : ℓ (u+x.2)≠0) :
    normalize u ℓ x=UniversalCircle4.shiftCircle u (phase ⟨ℓ (u+x.2),hx⟩)⁻¹ x := by
  apply Prod.ext
  · rfl
  · change normalizeScalar ℓ (u+x.2)-u=_
    congr 1
    change normalizeScalar ℓ (u+x.2)=(phase ⟨ℓ (u+x.2),hx⟩)⁻¹ • (u+x.2)
    apply eq_inv_smul_iff.mpr
    exact phase_smul_normalizeScalar ℓ hx

/-- Normalized physical representatives are constant on genuine circle orbits. -/
theorem normalize_shift (u : E) (ℓ : E →L[ℂ] ℂ) (z : Circle) (x : P × E) :
    normalize u ℓ (UniversalCircle4.shiftCircle u z x)=normalize u ℓ x := by
  apply Prod.ext
  · rfl
  · change normalizeScalar ℓ (u+((z : ℂ) • (u+x.2)-u))-u=_
    rw [physical_sub]
    exact congrArg (fun v => v-u) (normalizeScalar_circle ℓ z (u+x.2))

/-- Normalizing in a second chart and then in the first gives the same
representative; this is the exact transition cocycle on overlaps. -/
theorem normalize_normalize (u : E) (ℓ m : E →L[ℂ] ℂ) {x : P × E}
    (hx : m (u+x.2)≠0) : normalize u ℓ (normalize u m x)=normalize u ℓ x := by
  rw [normalize_eq_shift u m hx,normalize_shift]

theorem normalize_eq_self (u : E) (ℓ : E →L[ℂ] ℂ) {x : P × E}
    (hx : u+x.2 ∈ sliceSet ℓ) : normalize u ℓ x=x := by
  apply Prod.ext
  · rfl
  · change normalizeScalar ℓ (u+x.2)-u=x.2
    rw [normalizeScalar_eq_self ℓ hx]
    abel

theorem normalize_mem (S : Set (P × E)) (u : E) (ℓ : E →L[ℂ] ℂ)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S)
    {x : P × E} (hx : ℓ (u+x.2)≠0) : normalize u ℓ x ∈ S ↔ x ∈ S := by
  rw [normalize_eq_shift u ℓ hx]
  exact hS _ x

theorem functional_normalize_ne_zero_iff (u : E) (ℓ m : E →L[ℂ] ℂ)
    {x : P × E} (hx : m (u+x.2)≠0) :
    ℓ (u+(normalize u m x).2)≠0 ↔ ℓ (u+x.2)≠0 := by
  rw [normalize_eq_shift u m hx]
  change ℓ (u+((↑((phase ⟨m (u+x.2),hx⟩)⁻¹) : ℂ) • (u+x.2)-u))≠0 ↔ _
  rw [physical_sub]
  exact chartSet_circle ℓ _ _

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- The actual ambient transition formula is smooth in the original real norms
on the functional-nonzero overlap. No smooth quotient structure is presumed. -/
theorem normalize_contDiffAt (u : E) (ℓ : E →L[ℂ] ℂ) {x : P × E}
    (hx : ℓ (u+x.2)≠0) : ContDiffAt ℝ ∞ (normalize u ℓ) x :=
  contDiffAt_fst.prodMk (((normalizeScalar_contDiffAt ℓ hx).comp x
    (contDiffAt_const.add contDiffAt_snd)).sub contDiffAt_const)

theorem normalize_contDiffOn (u : E) (ℓ : E →L[ℂ] ℂ) :
    ContDiffOn ℝ ∞ (normalize (P := P) u ℓ) {x | ℓ (u+x.2)≠0} :=
  fun _ hx => (normalize_contDiffAt u ℓ hx).contDiffWithinAt

/-- Literal overlap of two positive physical phase slices. -/
abbrev Overlap (S : Set (P × E)) (u : E) (ℓ m : E →L[ℂ] ℂ) :=
  {x : PositiveSlice S u ℓ // m (u+x.val.val.2)≠0}

/-- The actual change of representative on the overlap. -/
def transition (S : Set (P × E)) (u : E) (ℓ m : E →L[ℂ] ℂ)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S) :
    Overlap S u ℓ m → Overlap S u m ℓ := fun x =>
  ⟨⟨⟨normalize u m x.val.val.val,
    (normalize_mem S u m hS x.property).mpr x.val.val.property⟩,by
      change u+(normalizeScalar m (u+x.val.val.val.2)-u) ∈ sliceSet m
      rw [physical_sub]
      exact normalizeScalar_mem_sliceSet m x.property⟩,by
    apply (functional_normalize_ne_zero_iff u ℓ m x.property).mpr
    exact sliceSet_subset_chartSet ℓ x.val.property⟩

private theorem continuous_normalize_overlap (S : Set (P × E)) (u : E)
    (ℓ m : E →L[ℂ] ℂ) :
    Continuous (fun x : Overlap S u ℓ m => normalize u m x.val.val.val) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hv : Continuous (fun y : Overlap S u ℓ m => y.val.val.val) := by fun_prop
  have hn : ContinuousAt (normalize u m) x.val.val.val :=
    (normalize_contDiffAt u m x.property).continuousAt
  exact ContinuousAt.comp (g := normalize u m)
    (f := fun y : Overlap S u ℓ m => y.val.val.val) (x := x) hn hv.continuousAt

/-- Actual transition homeomorphisms, with inverse identities proved from the
physical phase cocycle. Their ambient formulas are smooth on the whole overlap. -/
def overlapHomeomorph (S : Set (P × E)) (u : E) (ℓ m : E →L[ℂ] ℂ)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S) :
    Overlap S u ℓ m ≃ₜ Overlap S u m ℓ where
  toFun := transition S u ℓ m hS
  invFun := transition S u m ℓ hS
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    change normalize u ℓ (normalize u m x.val.val.val)=x.val.val.val
    rw [normalize_normalize u ℓ m x.property,normalize_eq_self u ℓ x.val.property]
  right_inv x := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    change normalize u m (normalize u ℓ x.val.val.val)=x.val.val.val
    rw [normalize_normalize u m ℓ x.property,normalize_eq_self u m x.val.property]
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_normalize_overlap S u ℓ m
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_normalize_overlap S u m ℓ

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
/-- The transition identifies the SAME original circle orbit, rather than just
an abstract homeomorphic point in another slice. -/
theorem transition_same_orbit (S : Set (P × E)) (u : E) (ℓ m : E →L[ℂ] ℂ)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S)
    (a : MulAction Circle S)
    (ha : ∀ (z : Circle) (x : S),
      (@SMul.smul Circle S a.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val)
    (x : Overlap S u ℓ m) :
    @Quotient.mk S (@MulAction.orbitRel Circle S _ a) (transition S u ℓ m hS x).val.val=
      @Quotient.mk S (@MulAction.orbitRel Circle S _ a) x.val.val := by
  let := a
  apply Quotient.sound
  refine ⟨(phase ⟨m (u+x.val.val.val.2),x.property⟩)⁻¹,?_⟩
  apply Subtype.ext
  change (@SMul.smul Circle S a.toSMul (phase ⟨m (u+x.val.val.val.2),x.property⟩)⁻¹ x.val.val).val=
    normalize u m x.val.val.val
  rw [ha]
  exact (normalize_eq_shift u m x.property).symm

end IndexTheory.Index.PhysicalPhaseTransition
#lint- only unusedArguments simpNF synTaut
