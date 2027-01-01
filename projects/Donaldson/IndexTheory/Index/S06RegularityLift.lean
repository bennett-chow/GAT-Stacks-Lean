import IndexTheory.Index.IrreducibleQuotientManifold
import IndexTheory.Index.CompactCircleQuotientProper
import Mathlib.Tactic.Linter

/-!
# S06 glue, step E: compact sets of the quotient locus and open images of upstairs sets

`OrientableAtlasNear` quantifies over compact sets `K` of the quotient locus
`IrreducibleQuotientManifold.openLocus act hc`, while a kernel orientation is produced upstairs,
on an open circle-invariant set `O` of `P × E`. This file moves between the two.
- `lift act hc K`: all original representatives of `K`. It is compact (the quotient map of the
  compact circle action is proper, `CompactCircleQuotientProper.compact_original`), contained in
  the equation fibre, physically nonzero and circle invariant, and every point of `K` has a
  representative in it (`exists_compact_lift`).
- `quotientImage act hc O`: the points of the locus with a representative in `O`. It is open for
  open `O`, since the orbit map of a group action is open (`isOpenMap_quotient_mk'_mul`). It
  contains `K` once `lift act hc K ⊆ O` (`exists_open_image`). When `O ∩ fibre` is circle
  invariant, every representative of one of its points lies in `O`.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.S06RegularityLift
open Set Topology
open RegularFiberQuotientPatch

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
  {f : P × E → F} {g : P × E → Z} {u : E} {η : Z}

/-- All original representatives of a set of the open quotient locus. -/
def lift (act : MulAction Circle (equationFiber f g η))
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _)
    (K : Set (IrreducibleQuotientManifold.openLocus (u := u) act hc)) : Set (P × E) :=
  Subtype.val '' (@Quotient.mk (equationFiber f g η) (@MulAction.orbitRel Circle _ _ act) ⁻¹'
    (Subtype.val '' K))

omit [InnerProductSpace ℂ E] in
theorem mem_lift_iff (act : MulAction Circle (equationFiber f g η))
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _)
    (K : Set (IrreducibleQuotientManifold.openLocus (u := u) act hc)) (x : equationFiber f g η) :
    x.val ∈ lift act hc K ↔
      ∃ q ∈ K, q.val = @Quotient.mk (equationFiber f g η) (@MulAction.orbitRel Circle _ _ act) x := by
  constructor
  · rintro ⟨y, ⟨q, hq, hqy⟩, hyx⟩
    obtain rfl : y = x := Subtype.ext hyx
    exact ⟨q, hq, hqy⟩
  · rintro ⟨q, hq, hqx⟩
    exact ⟨x, ⟨q, hq, hqx⟩, rfl⟩

omit [InnerProductSpace ℂ E] in
theorem lift_subset_fiber (act : MulAction Circle (equationFiber f g η))
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _)
    (K : Set (IrreducibleQuotientManifold.openLocus (u := u) act hc)) :
    lift act hc K ⊆ equationFiber f g η := by
  rintro x ⟨y, -, rfl⟩
  exact y.property

omit [InnerProductSpace ℂ E] in
/-- The lift of a compact set is compact: the quotient map is proper. -/
theorem isCompact_lift (act : MulAction Circle (equationFiber f g η))
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _)
    {K : Set (IrreducibleQuotientManifold.openLocus (u := u) act hc)} (hK : IsCompact K) :
    IsCompact (lift act hc K) :=
  (CompactCircleQuotientProper.compact_original (equationFiber f g η) act hc).2 _
    (hK.image continuous_subtype_val) |>.2

/-- The lift consists of irreducible (physically nonzero) solutions. -/
theorem lift_irreducible (act : MulAction Circle (equationFiber f g η))
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _)
    (ha : ∀ (z : Circle) (x : equationFiber f g η),
      (@SMul.smul Circle _ act.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val)
    (K : Set (IrreducibleQuotientManifold.openLocus (u := u) act hc)) :
    ∀ x ∈ lift act hc K, u+x.2 ≠ 0 := by
  rintro x ⟨y, ⟨q, -, hqy⟩, rfl⟩
  have hq := q.property
  change q.val ∈ IrreducibleQuotientLocus.locus u act at hq
  rw [hqy, IrreducibleQuotientLocus.mk_mem_locus_iff act ha] at hq
  exact hq

/-- The lift is invariant under the physical circle shift. -/
theorem lift_invariant (act : MulAction Circle (equationFiber f g η))
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _)
    (ha : ∀ (z : Circle) (x : equationFiber f g η),
      (@SMul.smul Circle _ act.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val)
    (K : Set (IrreducibleQuotientManifold.openLocus (u := u) act hc)) :
    ∀ (z : Circle) x, x ∈ lift act hc K → UniversalCircle4.shiftCircle u z x ∈ lift act hc K := by
  let := act
  rintro z x ⟨y, ⟨q, hq, hqy⟩, rfl⟩
  refine ⟨z • y, ⟨q, hq, ?_⟩, ha z y⟩
  rw [hqy]
  exact Quotient.sound ⟨z⁻¹, inv_smul_smul z y⟩

omit [InnerProductSpace ℂ E] in
/-- Every point of `K` has a representative in the lift. -/
theorem lift_covers (act : MulAction Circle (equationFiber f g η))
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _)
    (K : Set (IrreducibleQuotientManifold.openLocus (u := u) act hc)) :
    ∀ q ∈ K, ∃ x : equationFiber f g η, x.val ∈ lift act hc K ∧
      @Quotient.mk (equationFiber f g η) (@MulAction.orbitRel Circle _ _ act) x = q.val := by
  intro q hq
  obtain ⟨x, -, hx⟩ := q.property
  exact ⟨x, (mem_lift_iff act hc K x).2 ⟨q, hq, hx.symm⟩, hx⟩

/-- **Step E, compact half.** A compact set of the quotient locus is the image of a compact,
circle-invariant set of irreducible solutions upstairs. -/
theorem exists_compact_lift (act : MulAction Circle (equationFiber f g η))
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _)
    (ha : ∀ (z : Circle) (x : equationFiber f g η),
      (@SMul.smul Circle _ act.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val)
    (K : Set (IrreducibleQuotientManifold.openLocus (u := u) act hc)) (hK : IsCompact K) :
    ∃ L : Set (P × E), IsCompact L ∧ L ⊆ equationFiber f g η ∧ (∀ x ∈ L, u+x.2 ≠ 0) ∧
      (∀ (z : Circle) x, x ∈ L → UniversalCircle4.shiftCircle u z x ∈ L) ∧
      (∀ q ∈ K, ∃ x : equationFiber f g η, x.val ∈ L ∧
        @Quotient.mk (equationFiber f g η) (@MulAction.orbitRel Circle _ _ act) x = q.val) :=
  ⟨lift act hc K, isCompact_lift act hc hK, lift_subset_fiber act hc K,
    lift_irreducible act hc ha K, lift_invariant act hc ha K, lift_covers act hc K⟩

/-- The points of the quotient locus with a representative in the upstairs set `O`. -/
def quotientImage (act : MulAction Circle (equationFiber f g η))
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _) (O : Set (P × E)) :
    Set (IrreducibleQuotientManifold.openLocus (u := u) act hc) :=
  {q | ∃ x : equationFiber f g η, x.val ∈ O ∧
    @Quotient.mk (equationFiber f g η) (@MulAction.orbitRel Circle _ _ act) x = q.val}

omit [InnerProductSpace ℂ E] in
/-- **Step E, open half.** The image of the fibre part of an open set is open in the locus. -/
theorem isOpen_quotientImage (act : MulAction Circle (equationFiber f g η))
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _)
    {O : Set (P × E)} (hO : IsOpen O) : IsOpen (quotientImage (u := u) act hc O) := by
  let := act
  let := hc
  have he : quotientImage (u := u) act hc O = Subtype.val ⁻¹'
      (@Quotient.mk (equationFiber f g η) (@MulAction.orbitRel Circle _ _ act) ''
        {x : equationFiber f g η | x.val ∈ O}) := by
    ext q
    constructor
    · rintro ⟨x, hx, hxq⟩
      exact ⟨x, hx, hxq⟩
    · rintro ⟨x, hx, hxq⟩
      exact ⟨x, hx, hxq⟩
  rw [he]
  exact (isOpenMap_quotient_mk'_mul _ (hO.preimage continuous_subtype_val)).preimage
    continuous_subtype_val

/-- The image as an open set of the locus. -/
def quotientImageOpens (act : MulAction Circle (equationFiber f g η))
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _)
    (O : Set (P × E)) (hO : IsOpen O) :
    TopologicalSpace.Opens (IrreducibleQuotientManifold.openLocus (u := u) act hc) :=
  ⟨quotientImage act hc O, isOpen_quotientImage act hc hO⟩

omit [InnerProductSpace ℂ E] in
@[simp] theorem coe_quotientImageOpens (act : MulAction Circle (equationFiber f g η))
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _)
    (O : Set (P × E)) (hO : IsOpen O) :
    (quotientImageOpens (u := u) act hc O hO :
      Set (IrreducibleQuotientManifold.openLocus (u := u) act hc)) = quotientImage act hc O := rfl

/-- If `O ∩ fibre` is circle invariant, every representative of a point of the image lies in
`O`. -/
theorem mem_of_mem_quotientImage (act : MulAction Circle (equationFiber f g η))
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _)
    (ha : ∀ (z : Circle) (x : equationFiber f g η),
      (@SMul.smul Circle _ act.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val)
    {O : Set (P × E)}
    (hO : ∀ (z : Circle) x, x ∈ O ∩ equationFiber f g η → UniversalCircle4.shiftCircle u z x ∈ O)
    {q : IrreducibleQuotientManifold.openLocus (u := u) act hc} (hq : q ∈ quotientImage act hc O)
    (x : equationFiber f g η)
    (hx : @Quotient.mk (equationFiber f g η) (@MulAction.orbitRel Circle _ _ act) x = q.val) :
    x.val ∈ O := by
  let := act
  obtain ⟨y, hy, hyq⟩ := hq
  obtain ⟨z, hz⟩ := Quotient.exact (hx.trans hyq.symm)
  have hxz : x.val = UniversalCircle4.shiftCircle u z y.val := by
    rw [← ha z y]
    exact congrArg Subtype.val hz.symm
  rw [hxz]
  exact hO z y.val ⟨hy, y.property⟩

/-- **Step E, assembled.** An open upstairs set containing the lift of `K` gives an open set of
the locus containing `K`, all of whose points have a representative in `O`; if `O ∩ fibre` is
circle invariant, all their representatives lie in `O`. -/
theorem exists_open_image (act : MulAction Circle (equationFiber f g η))
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _)
    (ha : ∀ (z : Circle) (x : equationFiber f g η),
      (@SMul.smul Circle _ act.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val)
    (K : Set (IrreducibleQuotientManifold.openLocus (u := u) act hc)) (L : Set (P × E))
    (hL : ∀ q ∈ K, ∃ x : equationFiber f g η, x.val ∈ L ∧
      @Quotient.mk (equationFiber f g η) (@MulAction.orbitRel Circle _ _ act) x = q.val)
    {O : Set (P × E)} (hO : IsOpen O) (hLO : L ⊆ O)
    (hOinv : ∀ (z : Circle) x, x ∈ O ∩ equationFiber f g η →
      UniversalCircle4.shiftCircle u z x ∈ O) :
    ∃ U : TopologicalSpace.Opens (IrreducibleQuotientManifold.openLocus (u := u) act hc),
      K ⊆ U ∧
      (∀ q ∈ U, ∃ x : equationFiber f g η, x.val ∈ O ∧
        @Quotient.mk (equationFiber f g η) (@MulAction.orbitRel Circle _ _ act) x = q.val) ∧
      ∀ q ∈ U, ∀ x : equationFiber f g η,
        @Quotient.mk (equationFiber f g η) (@MulAction.orbitRel Circle _ _ act) x = q.val →
          x.val ∈ O := by
  refine ⟨quotientImageOpens act hc O hO, ?_, fun q hq => hq,
    fun q hq x hx => mem_of_mem_quotientImage act hc ha hOinv hq x hx⟩
  intro q hq
  obtain ⟨x, hxL, hxq⟩ := hL q hq
  exact ⟨x, hLO hxL, hxq⟩

end IndexTheory.Index.S06RegularityLift

#lint- only unusedArguments simpNF checkType synTaut
