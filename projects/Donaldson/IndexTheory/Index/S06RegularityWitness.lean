import IndexTheory.Index.S06RegularityChart
import Mathlib.Tactic.Linter

/-!
# S06 glue, step D (witness level): joint regularity on the whole irreducible locus

A quotient chart witness `IrreducibleQuotientManifold.Witness act k q` has source
`mk '' {x | x ∈ data.chart.source ∧ …}` (`Witness.spec`). Every original point whose orbit lies
in that source is a circle translate of a point of the positive phase chart, where
`S06RegularityChart.surjective_prod_of_data` gives a surjective `d(G, f1)`; the translate keeps
it (`S06RegularityChart.surjective_prod_shift`). A witness family covers the whole locus, so every
irreducible solution in the fibre has surjective `d(G, f1)`.
- `surjective_of_witness`: at every representative of a point of one witness's chart source;
- `surjective_of_family`: at every irreducible solution, for any witness family;
- `surjective_of_mk_mem_locus`: at every representative of a point of the locus.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.S06RegularityWitness
open Set Topology
open RegularFiberQuotientPatch S06RegularityChart

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {G : P × E → F} {f1 : P × E → Z} {u : E} {η : Z}

/-- **Joint regularity on one witness chart.** Every original representative of a point of the
quotient chart source of a witness has surjective `(fderiv G x).prod (fderiv f1 x)`. -/
theorem surjective_of_witness
    (hG : Differentiable ℝ G) (hf1 : Differentiable ℝ f1)
    (hGeq : ∀ (z : Circle) y, G (UniversalCircle4.shiftCircle u z y) = (z : ℂ) • G y)
    (hfeq : ∀ (z : Circle) y, f1 (UniversalCircle4.shiftCircle u z y) = f1 y)
    {act : MulAction Circle (equationFiber G f1 η)}
    (ha : ∀ (z : Circle) (x : equationFiber G f1 η),
      (@SMul.smul Circle _ act.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val)
    {k : ℤ} {q : IrreducibleQuotientLocus.locus u act}
    (w : IrreducibleQuotientManifold.Witness act k q) (x : equationFiber G f1 η)
    (hx : @Quotient.mk (equationFiber G f1 η) (@MulAction.orbitRel Circle _ _ act) x ∈
      w.chart.source) :
    Function.Surjective ((fderiv ℝ G x.val).prod (fderiv ℝ f1 x.val)) := by
  let := act
  rw [w.spec.1] at hx
  obtain ⟨y, ⟨hy, -⟩, hyx⟩ := hx
  obtain ⟨z, hz⟩ := Quotient.exact hyx.symm
  have hxz : x.val = UniversalCircle4.shiftCircle u z y.val := by
    rw [← ha z y]
    exact congrArg Subtype.val hz.symm
  rw [hxz]
  exact surjective_prod_shift G f1 u hG hf1 hGeq hfeq z
    (surjective_prod_of_data w.data hy (hG _) (hf1 _))

/-- **Joint regularity on the irreducible locus (step D).** For ANY witness family over the
irreducible quotient locus, every irreducible solution in the fibre has surjective
`(fderiv G x).prod (fderiv f1 x)`. -/
theorem surjective_of_family
    (hG : Differentiable ℝ G) (hf1 : Differentiable ℝ f1)
    (hGeq : ∀ (z : Circle) y, G (UniversalCircle4.shiftCircle u z y) = (z : ℂ) • G y)
    (hfeq : ∀ (z : Circle) y, f1 (UniversalCircle4.shiftCircle u z y) = f1 y)
    {act : MulAction Circle (equationFiber G f1 η)}
    (ha : ∀ (z : Circle) (x : equationFiber G f1 η),
      (@SMul.smul Circle _ act.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val)
    {k : ℤ} (w : ∀ q : IrreducibleQuotientLocus.locus u act,
      IrreducibleQuotientManifold.Witness act k q)
    {x : P × E} (hx : x ∈ equationFiber G f1 η) (hnz : u+x.2 ≠ 0) :
    Function.Surjective ((fderiv ℝ G x).prod (fderiv ℝ f1 x)) :=
  surjective_of_witness hG hf1 hGeq hfeq ha
    (w ⟨@Quotient.mk (equationFiber G f1 η) (@MulAction.orbitRel Circle _ _ act) ⟨x, hx⟩,
      ⟨x, hx⟩, hnz, rfl⟩) ⟨x, hx⟩ (w _).covers

/-- Joint regularity at every representative of a point of the irreducible locus. -/
theorem surjective_of_mk_mem_locus
    (hG : Differentiable ℝ G) (hf1 : Differentiable ℝ f1)
    (hGeq : ∀ (z : Circle) y, G (UniversalCircle4.shiftCircle u z y) = (z : ℂ) • G y)
    (hfeq : ∀ (z : Circle) y, f1 (UniversalCircle4.shiftCircle u z y) = f1 y)
    {act : MulAction Circle (equationFiber G f1 η)}
    (ha : ∀ (z : Circle) (x : equationFiber G f1 η),
      (@SMul.smul Circle _ act.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val)
    {k : ℤ} (w : ∀ q : IrreducibleQuotientLocus.locus u act,
      IrreducibleQuotientManifold.Witness act k q)
    (x : equationFiber G f1 η)
    (hx : @Quotient.mk (equationFiber G f1 η) (@MulAction.orbitRel Circle _ _ act) x ∈
      IrreducibleQuotientLocus.locus u act) :
    Function.Surjective ((fderiv ℝ G x.val).prod (fderiv ℝ f1 x.val)) :=
  surjective_of_family hG hf1 hGeq hfeq ha w x.property
    ((IrreducibleQuotientLocus.mk_mem_locus_iff act ha x).1 hx)

end IndexTheory.Index.S06RegularityWitness

#lint- only unusedArguments simpNF checkType synTaut
