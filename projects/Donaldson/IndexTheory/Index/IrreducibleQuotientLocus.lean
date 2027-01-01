import IndexTheory.Index.RegularFiberQuotientCompatibility
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.IrreducibleQuotientLocus
open Set Topology
open RegularFiberQuotientPatch RegularFiberQuotientCompatibility PositivePhaseChartData
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {f : P × E → F} {g : P × E → Z} {u : E} {η : Z}

/-- The literal image of physically nonzero solutions in the original orbit quotient. -/
def locus (u : E) (act : MulAction Circle (equationFiber f g η)) :
    Set (UniversalCircleQuotient4.orbitQuotient act) :=
  @Quotient.mk (equationFiber f g η) (@MulAction.orbitRel Circle _ _ act) ''
    {x : equationFiber f g η | u+x.val.2 ≠ 0}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℝ E]
  [NormedSpace ℝ F] [NormedSpace ℝ Z] in
theorem physical_nonzero_shift (u : E) (z : Circle) (x : P × E) :
    u+(UniversalCircle4.shiftCircle u z x).2 ≠ 0 ↔ u+x.2 ≠ 0 := by
  have he : u+(UniversalCircle4.shiftCircle u z x).2=(z : ℂ) • (u+x.2) := by
    dsimp [UniversalCircle4.shiftCircle]
    abel
  rw [he,smul_ne_zero_iff]
  exact and_iff_right z.coe_ne_zero

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℝ E] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
/-- Nonzero membership is independent of the representative, using the actual shifted action. -/
theorem mk_mem_locus_iff (act : MulAction Circle (equationFiber f g η))
    (ha : ∀ (z : Circle) (x : equationFiber f g η),
      (@SMul.smul Circle _ act.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val)
    (x : equationFiber f g η) :
    @Quotient.mk (equationFiber f g η) (@MulAction.orbitRel Circle _ _ act) x ∈ locus u act ↔
      u+x.val.2 ≠ 0 := by
  let :=  act
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨z,hz⟩ := Quotient.exact he
    have hxy : UniversalCircle4.shiftCircle u z x.val=y.val :=
      (ha z x).symm.trans (congrArg Subtype.val hz)
    exact (physical_nonzero_shift u z x.val).mp (hxy ▸ hy)
  · intro hx
    exact ⟨x,hx,rfl⟩

omit [InnerProductSpace ℂ E] [NormedSpace ℝ P] [NormedSpace ℝ E] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
/-- Openness is proved in the original quotient topology, independently of chart existence. -/
theorem isOpen_locus (act : MulAction Circle (equationFiber f g η))
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _) :
    IsOpen (locus u act) := by
  let :=  act
  let :=  hc
  apply isOpenMap_quotient_mk'_mul
  exact isOpen_ne.preimage (show Continuous (fun x : equationFiber f g η => u+x.val.2) by fun_prop)

/-- Every actual positive phase chart lies wholly in the irreducible quotient locus. -/
theorem source_subset_locus {ψ : E} {a : P × E} (A : Data f g u ψ a)
    (act : MulAction Circle (equationFiber f g η))
    (e : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
      (derivative f g u ψ a).ker) (he : Spec A η act e) :
    e.source ⊆ locus u act := by
  rw [he.1]
  rintro q ⟨x,⟨_,hx⟩,rfl⟩
  refine ⟨x,?_,rfl⟩
  intro hz
  have hn := CirclePhaseSlice.sliceSet_subset_chartSet (innerSL ℂ ψ) hx
  exact hn (by rw [hz,map_zero])

/-- Data at every original nonzero solution produces a chart covering every
point of the open quotient locus. No quotient-chart premise is used. -/
theorem exists_covering_chart
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ equationFiber f g η ↔
      x ∈ equationFiber f g η)
    (act : MulAction Circle (equationFiber f g η))
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _)
    (ha : ∀ (z : Circle) (x : equationFiber f g η),
      (@SMul.smul Circle _ act.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val)
    (hData : ∀ x : equationFiber f g η, u+x.val.2 ≠ 0 →
      Nonempty (Data f g u (u+x.val.2) x.val))
    (q : locus u act) :
    ∃ (x : equationFiber f g η) (A : Data f g u (u+x.val.2) x.val)
      (e : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
        (derivative f g u (u+x.val.2) x.val).ker),
      Spec A η act e ∧ q.val ∈ e.source ∧ e.source ⊆ locus u act := by
  obtain ⟨x,hx,hq⟩ := q.property
  obtain ⟨A⟩ := hData x hx
  obtain ⟨e,he⟩ := exists_spec A η x.property.2 hS act hc ha
  refine ⟨x,A,e,he,?_,source_subset_locus A act e he⟩
  rw [he.1]
  exact ⟨x,⟨A.center_mem,A.center_phase.2⟩,hq⟩
end IndexTheory.Index.IrreducibleQuotientLocus
#lint- only unusedArguments simpNF synTaut
