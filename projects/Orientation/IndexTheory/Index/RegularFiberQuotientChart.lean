import IndexTheory.Index.RegularFiberQuotientPatch
import IndexTheory.Index.ParameterQuotientChart
import IndexTheory.Index.RetainedPhysicalQuotient
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.RegularFiberQuotientChart
open Set Topology
open RegularFiberQuotientPatch PositivePhaseChartData
open SplitSubmersionLevelSet UniversalPhaseSlice4

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {f : P × E → F} {g : P × E → Z} {u ψ : E} {a : P × E}

/-- The regular-equation chart becomes an actual open chart in the original
solution orbit quotient. Its center, inverse representatives, source and target
are all specified on the literal original carriers. -/
theorem exists_quotient_chart (A : Data f g u ψ a) (η : Z) (hlevel : g a=η)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ equationFiber f g η ↔
      x ∈ equationFiber f g η)
    (act : MulAction Circle (equationFiber f g η))
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _)
    (ha : ∀ (z : Circle) (x : equationFiber f g η),
      (@SMul.smul Circle _ act.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val) :
    ∃ e : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
        (derivative f g u ψ a).ker,
      e.source=@Quotient.mk (equationFiber f g η) (@MulAction.orbitRel Circle _ _ act) ''
        {x : equationFiber f g η | x.val ∈ A.chart.source ∧
          u+x.val.2 ∈ CirclePhaseSlice.sliceSet (innerSL ℂ ψ)} ∧
      e.target=parameterDomain A.chart ((0,0),η) ∧
      @Quotient.mk (equationFiber f g η) (@MulAction.orbitRel Circle _ _ act)
        ⟨a,A.center_phase.1,hlevel⟩ ∈ e.source ∧
      (∀ v : parameterDomain A.chart ((0,0),η),
        e (@Quotient.mk (equationFiber f g η) (@MulAction.orbitRel Circle _ _ act)
          (parameterSlice A η v).val)=v.val) ∧
      (∀ v : parameterDomain A.chart ((0,0),η),
        e.symm v.val=@Quotient.mk (equationFiber f g η) (@MulAction.orbitRel Circle _ _ act)
          (parameterSlice A η v).val) := by
  obtain ⟨j,hj,hrep,hrange⟩ := exists_parameter_quotient_embedding A η hS act hc ha
  let v0 := A.fiberHomeomorph η ⟨a,A.center_mem,A.center_phase,hlevel⟩
  let : Nonempty (parameterDomain A.chart ((0,0),η)) := ⟨v0⟩
  let e := ParameterQuotientChart.chart (isOpen_parameterDomain A.chart ((0,0),η)) j hj
  refine ⟨e,(ParameterQuotientChart.chart_source _ j hj).trans hrange,
    ParameterQuotientChart.chart_target _ j hj,?_,?_,?_⟩
  · change Quotient.mk _ _ ∈ e.source
    rw [show e.source=range j from ParameterQuotientChart.chart_source _ j hj,hrange]
    exact ⟨⟨a,A.center_phase.1,hlevel⟩,⟨A.center_mem,A.center_phase.2⟩,rfl⟩
  · intro v
    rw [← hrep v]
    exact ParameterQuotientChart.chart_apply _ j hj v
  · intro v
    exact (ParameterQuotientChart.chart_symm_apply _ j hj v.val v.property).trans (hrep v)

/-- The required action and its continuity are constructed from the literal
physical shift, rather than supplied as quotient-manifold assumptions. -/
abbrev physicalAction (f : P × E → F) (g : P × E → Z) (u : E) (η : Z)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ equationFiber f g η ↔
      x ∈ equationFiber f g η) : MulAction Circle (equationFiber f g η) :=
  RetainedPhysicalQuotient.physicalAction (equationFiber f g η) u hS

omit [NormedSpace ℝ P] [NormedSpace ℝ E] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem physicalAction_continuous (f : P × E → F) (g : P × E → Z) (u : E) (η : Z)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ equationFiber f g η ↔
      x ∈ equationFiber f g η) :
    @ContinuousSMul Circle (equationFiber f g η) (physicalAction f g u η hS).toSMul _ _ :=
  RetainedPhysicalQuotient.continuous_actual_action (equationFiber f g η) u
    (physicalAction f g u η hS) (fun _ _ => rfl)

end IndexTheory.Index.RegularFiberQuotientChart
#lint- only unusedArguments simpNF synTaut
