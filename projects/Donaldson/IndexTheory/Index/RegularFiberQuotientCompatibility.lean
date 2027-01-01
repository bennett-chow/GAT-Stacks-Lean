import IndexTheory.Index.QuotientPhaseRegion
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.RegularFiberQuotientCompatibility
open Set Topology
open RegularFiberQuotientPatch RegularFiberQuotientChart PositivePhaseChartData
open SplitSubmersionLevelSet UniversalPhaseSlice4
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {f : P × E → F} {g : P × E → Z} {u ψ₁ ψ₂ : E} {a₁ a₂ : P × E}

/-- Exact coordinate contract for the already constructed original quotient chart. -/
def Spec (A : Data f g u ψ₁ a₁) (η : Z) (act : MulAction Circle (equationFiber f g η))
    (e : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
      (derivative f g u ψ₁ a₁).ker) : Prop :=
  e.source=@Quotient.mk (equationFiber f g η) (@MulAction.orbitRel Circle _ _ act) ''
    {x : equationFiber f g η | x.val ∈ A.chart.source ∧
      u+x.val.2 ∈ CirclePhaseSlice.sliceSet (innerSL ℂ ψ₁)} ∧
  e.target=parameterDomain A.chart ((0,0),η) ∧
  (∀ v : parameterDomain A.chart ((0,0),η),
    e (@Quotient.mk (equationFiber f g η) (@MulAction.orbitRel Circle _ _ act)
      (parameterSlice A η v).val)=v.val) ∧
  (∀ v : parameterDomain A.chart ((0,0),η),
    e.symm v.val=@Quotient.mk (equationFiber f g η) (@MulAction.orbitRel Circle _ _ act)
      (parameterSlice A η v).val)

theorem exists_spec (A : Data f g u ψ₁ a₁) (η : Z) (hlevel : g a₁=η)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ equationFiber f g η ↔
      x ∈ equationFiber f g η)
    (act : MulAction Circle (equationFiber f g η))
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _)
    (ha : ∀ (z : Circle) (x : equationFiber f g η),
      (@SMul.smul Circle _ act.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val) :
    ∃ e, Spec A η act e := by
  obtain ⟨e,hs,ht,_,he,hi⟩ := exists_quotient_chart A η hlevel hS act hc ha
  exact ⟨e,hs,ht,he,hi⟩

theorem parameterSlice_val (A : Data f g u ψ₁ a₁) (η : Z)
    (v : parameterDomain A.chart ((0,0),η)) :
    (parameterSlice A η v).val.val=parametrization A.chart ((0,0),η) v := rfl

theorem parameterSlice_fiberPoint (A : Data f g u ψ₁ a₁) (η : Z)
    (v : parameterDomain A.chart ((0,0),η)) :
    (parameterSlice A η v).val=
      PhaseFiberCocycle.fiberPoint f g u (innerSL ℂ ψ₁) A.chart A.chart_eq η v := rfl

/-- The analytic normalization overlap is precisely the actual quotient-chart
overlap, not merely a smaller sufficient domain. -/
theorem exact_overlap (A : Data f g u ψ₁ a₁) (B : Data f g u ψ₂ a₂) (η : Z)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ equationFiber f g η ↔
      x ∈ equationFiber f g η)
    (act : MulAction Circle (equationFiber f g η))
    (ha : ∀ (z : Circle) (x : equationFiber f g η),
      (@SMul.smul Circle _ act.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val)
    (eA : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
      (derivative f g u ψ₁ a₁).ker)
    (eB : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
      (derivative f g u ψ₂ a₂).ker)
    (hA : Spec A η act eA) (hB : Spec B η act eB) :
    (eA.symm.trans eB).source=
      PhaseFiberTransition.overlap u (innerSL ℂ ψ₂) A.chart B.chart η := by
  ext v
  change (v ∈ eA.target ∧ eA.symm v ∈ eB.source) ↔ _
  rw [hA.2.1]
  constructor
  · rintro ⟨hv,hq⟩
    rw [hA.2.2.2 ⟨v,hv⟩,hB.1] at hq
    have h := (QuotientPhaseRegion.quotient_mem_positive_region_iff
      (equationFiber f g η) B.chart.source u (innerSL ℂ ψ₂) hS act ha
      (parameterSlice A η ⟨v,hv⟩).val).mp hq
    exact ⟨hv,h.1,h.2⟩
  · intro hv
    refine ⟨hv.1,?_⟩
    rw [hA.2.2.2 ⟨v,hv.1⟩,hB.1]
    exact (QuotientPhaseRegion.quotient_mem_positive_region_iff
      (equationFiber f g η) B.chart.source u (innerSL ℂ ψ₂) hS act ha
      (parameterSlice A η ⟨v,hv.1⟩).val).mpr ⟨hv.2.1,hv.2.2⟩

/-- The actual quotient coordinate change is the proved physical phase change. -/
theorem exact_transition (A : Data f g u ψ₁ a₁) (B : Data f g u ψ₂ a₂) (η : Z)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ equationFiber f g η ↔
      x ∈ equationFiber f g η)
    (act : MulAction Circle (equationFiber f g η))
    (ha : ∀ (z : Circle) (x : equationFiber f g η),
      (@SMul.smul Circle _ act.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val)
    (eA : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
      (derivative f g u ψ₁ a₁).ker)
    (eB : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
      (derivative f g u ψ₂ a₂).ker)
    (hA : Spec A η act eA) (hB : Spec B η act eB)
    {v : (derivative f g u ψ₁ a₁).ker}
    (hv : v ∈ (eA.symm.trans eB).source) :
    (eA.symm.trans eB) v=
      PhaseFiberTransition.transition u (innerSL ℂ ψ₂) (derivative f g u ψ₂ a₂)
        B.rightInverse B.comp_rightInverse A.chart η v := by
  have ho : v ∈ PhaseFiberTransition.overlap u (innerSL ℂ ψ₂) A.chart B.chart η :=
    (exact_overlap A B η hS act ha eA eB hA hB) ▸ hv
  let w : parameterDomain B.chart ((0,0),η) :=
    ⟨PhaseFiberTransition.transition u (innerSL ℂ ψ₂) (derivative f g u ψ₂ a₂)
      B.rightInverse B.comp_rightInverse A.chart η v,
      PhaseFiberTransition.transition_mem f g u (innerSL ℂ ψ₁) (innerSL ℂ ψ₂)
        A.chart B.chart A.chart_eq B.chart_eq η hS ho⟩
  have hq := PhaseFiberCocycle.transition_same_orbit f g u (innerSL ℂ ψ₁) (innerSL ℂ ψ₂)
    A.chart B.chart A.chart_eq B.chart_eq η hS act ha ho
  have hq' :
      @Quotient.mk (equationFiber f g η) (@MulAction.orbitRel Circle _ _ act)
        (parameterSlice B η w).val=
      @Quotient.mk (equationFiber f g η) (@MulAction.orbitRel Circle _ _ act)
        (parameterSlice A η ⟨v,ho.1⟩).val := hq
  change eB (eA.symm v)=w.val
  calc
    eB (eA.symm v)=eB (@Quotient.mk (equationFiber f g η)
      (@MulAction.orbitRel Circle _ _ act) (parameterSlice A η ⟨v,ho.1⟩).val) :=
        congrArg eB (hA.2.2.2 ⟨v,ho.1⟩)
    _=eB (@Quotient.mk (equationFiber f g η)
      (@MulAction.orbitRel Circle _ _ act) (parameterSlice B η w).val) := congrArg eB hq'.symm
    _=w.val := hB.2.2.1 w

variable [IsScalarTower ℝ ℂ E]

/-- Smoothness now holds on the whole genuine quotient-chart overlap. -/
theorem smooth_transition (A : Data f g u ψ₁ a₁) (B : Data f g u ψ₂ a₂) (η : Z)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ equationFiber f g η ↔
      x ∈ equationFiber f g η)
    (act : MulAction Circle (equationFiber f g η))
    (ha : ∀ (z : Circle) (x : equationFiber f g η),
      (@SMul.smul Circle _ act.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val)
    (eA : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
      (derivative f g u ψ₁ a₁).ker)
    (eB : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
      (derivative f g u ψ₂ a₂).ker)
    (hA : Spec A η act eA) (hB : Spec B η act eB) :
    ContDiffOn ℝ ∞ (eA.symm.trans eB) (eA.symm.trans eB).source := by
  have h := PhaseFiberTransition.contDiffOn_transition u (innerSL ℂ ψ₂)
    (derivative f g u ψ₂ a₂) B.rightInverse B.comp_rightInverse A.chart B.chart A.inverse_smooth η
  rw [← exact_overlap A B η hS act ha eA eB hA hB] at h
  exact h.congr (fun v hv => exact_transition A B η hS act ha eA eB hA hB hv)

end IndexTheory.Index.RegularFiberQuotientCompatibility
#lint- only unusedArguments simpNF synTaut
