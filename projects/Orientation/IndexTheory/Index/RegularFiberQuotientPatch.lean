import IndexTheory.Index.PositivePhaseChartData
import IndexTheory.Index.PhysicalSliceQuotientAtlas
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.RegularFiberQuotientPatch
open Set Topology
open PhysicalPhaseTrivialization PositivePhaseChartData
open SplitSubmersionLevelSet UniversalPhaseSlice4

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {f : P × E → F} {g : P × E → Z} {u ψ : E} {a : P × E}

/-- The original two-equation fiber, with its inherited topology. -/
abbrev equationFiber (f : P × E → F) (g : P × E → Z) (η : Z) : Set (P × E) :=
  {x | f x=0 ∧ g x=η}

/-- Restricting the actual phase fiber to the constructed chart source is
exactly an open subset of the original positive slice. -/
def sliceRestriction (A : Data f g u ψ a) (η : Z) :
    {x : P × E // x ∈ A.chart.source ∧
      x ∈ phaseSliceSet f u (innerSL ℂ ψ) ∧ g x=η} ≃ₜ
      {x : PositiveSlice (equationFiber f g η) u (innerSL ℂ ψ) //
        x.val.val ∈ A.chart.source} where
  toFun x := ⟨⟨⟨x.val,⟨x.property.2.1.1,x.property.2.2⟩⟩,
    x.property.2.1.2⟩,x.property.1⟩
  invFun x := ⟨x.val.val.val,⟨x.property,⟨x.val.val.property.1,x.val.property⟩,
    x.val.val.property.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The actual finite-kernel parameters embed openly into the positive slice;
no quotient or manifold structure is assumed. -/
def parameterSlice (A : Data f g u ψ a) (η : Z) :
    parameterDomain A.chart ((0,0),η) →
      PositiveSlice (equationFiber f g η) u (innerSL ℂ ψ) :=
  Subtype.val ∘ sliceRestriction A η ∘ (A.fiberHomeomorph η).symm

theorem parameterSlice_isOpenEmbedding (A : Data f g u ψ a) (η : Z) :
    IsOpenEmbedding (parameterSlice A η) := by
  have ho : IsOpen {x : PositiveSlice (equationFiber f g η) u (innerSL ℂ ψ) |
      x.val.val ∈ A.chart.source} :=
    A.chart.open_source.preimage (by fun_prop)
  exact ho.isOpenEmbedding_subtypeVal.comp
    ((sliceRestriction A η).isOpenEmbedding.comp (A.fiberHomeomorph η).symm.isOpenEmbedding)

/-- The constructed finite-dimensional regular chart maps openly into the
literal original solution orbit quotient, with exact orbit representatives. -/
theorem exists_parameter_quotient_embedding (A : Data f g u ψ a) (η : Z)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ equationFiber f g η ↔
      x ∈ equationFiber f g η)
    (act : MulAction Circle (equationFiber f g η))
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _)
    (ha : ∀ (z : Circle) (x : equationFiber f g η),
      (@SMul.smul Circle _ act.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val) :
    ∃ j : parameterDomain A.chart ((0,0),η) →
        UniversalCircleQuotient4.orbitQuotient act,
      IsOpenEmbedding j ∧
      (∀ v, j v=@Quotient.mk (equationFiber f g η)
        (@MulAction.orbitRel Circle _ _ act) (parameterSlice A η v).val) ∧
      range j=@Quotient.mk (equationFiber f g η)
        (@MulAction.orbitRel Circle _ _ act) ''
          {x : equationFiber f g η | x.val ∈ A.chart.source ∧
            u+x.val.2 ∈ CirclePhaseSlice.sliceSet (innerSL ℂ ψ)} := by
  obtain ⟨k,hk,hrep,_⟩ := PhysicalSliceQuotientAtlas.actual_slice_open_embedding
    (equationFiber f g η) u hS act hc ha (innerSL ℂ ψ)
  refine ⟨k ∘ parameterSlice A η,hk.comp (parameterSlice_isOpenEmbedding A η),
    fun v => hrep _,?_⟩
  ext q
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨(parameterSlice A η v).val,⟨?_,(parameterSlice A η v).property⟩,(hrep _).symm⟩
    exact (sliceRestriction A η ((A.fiberHomeomorph η).symm v)).property
  · rintro ⟨x,⟨hx,hpos⟩,rfl⟩
    let s : PositiveSlice (equationFiber f g η) u (innerSL ℂ ψ) := ⟨x,hpos⟩
    let v := A.fiberHomeomorph η ((sliceRestriction A η).symm ⟨s,hx⟩)
    refine ⟨v,?_⟩
    have hv : parameterSlice A η v=s := by
      simp [parameterSlice,v,Function.comp_def]
    change k (parameterSlice A η v)=Quotient.mk _ x
    rw [hv,hrep]

end IndexTheory.Index.RegularFiberQuotientPatch
#lint- only unusedArguments simpNF synTaut
