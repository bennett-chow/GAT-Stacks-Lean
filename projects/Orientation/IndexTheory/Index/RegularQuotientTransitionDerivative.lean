import IndexTheory.Index.PhaseFiberTransitionDerivative
import IndexTheory.Index.RegularFiberQuotientCompatibility
import Mathlib.Tactic.Linter

/-! Derivatives of the actual quotient charts, on the complete quotient
overlap. Their formula is tied to the original physical representatives. -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.RegularQuotientTransitionDerivative
open Set Topology Filter
open scoped ContDiff
open RegularFiberQuotientPatch RegularFiberQuotientCompatibility PositivePhaseChartData
open SplitSubmersionLevelSet UniversalPhaseSlice4

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {f : P × E → F} {g : P × E → Z} {u ψ₁ ψ₂ : E} {a₁ a₂ : P × E}

variable (A : Data f g u ψ₁ a₁) (B : Data f g u ψ₂ a₂) (η : Z)
  (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ equationFiber f g η ↔
    x ∈ equationFiber f g η)
  (act : MulAction Circle (equationFiber f g η))
  (ha : ∀ (z : Circle) (x : equationFiber f g η),
    (@SMul.smul Circle _ act.toSMul z x).val = UniversalCircle4.shiftCircle u z x.val)
  (eA : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
    (derivative f g u ψ₁ a₁).ker)
  (eB : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
    (derivative f g u ψ₂ a₂).ker)
  (hA : Spec A η act eA) (hB : Spec B η act eB)

include hS ha hA hB

omit [IsScalarTower ℝ ℂ E] in
/-- Eventual equality on the genuine open quotient overlap identifies the
actual quotient derivative with the normalization coordinate derivative. -/
theorem fderiv_exact {v : (derivative f g u ψ₁ a₁).ker}
    (hv : v ∈ (eA.symm.trans eB).source) :
    fderiv ℝ (eA.symm.trans eB) v =
      fderiv ℝ (PhaseFiberTransition.transition u (innerSL ℂ ψ₂)
        (derivative f g u ψ₂ a₂) B.rightInverse B.comp_rightInverse A.chart η) v := by
  have hevent : (eA.symm.trans eB) =ᶠ[𝓝 v]
      PhaseFiberTransition.transition u (innerSL ℂ ψ₂)
        (derivative f g u ψ₂ a₂) B.rightInverse B.comp_rightInverse A.chart η := by
    filter_upwards [(eA.symm.trans eB).open_source.mem_nhds hv] with w hw
    exact exact_transition A B η hS act ha eA eB hA hB hw
  exact hevent.fderiv_eq

/-- The tangent square for the original quotient chart transition at every
overlap point. Both parametrizations are the actual inverse ambient charts. -/
theorem parametrization_tangent_square {v : (derivative f g u ψ₁ a₁).ker}
    (hv : v ∈ (eA.symm.trans eB).source) :
    (fderiv ℝ (parametrization B.chart ((0,0),η)) ((eA.symm.trans eB) v)).comp
        (fderiv ℝ (eA.symm.trans eB) v) =
      (fderiv ℝ (PhysicalPhaseTransition.normalize u (innerSL ℂ ψ₂))
        (parametrization A.chart ((0,0),η) v)).comp
        (fderiv ℝ (parametrization A.chart ((0,0),η)) v) := by
  rw [fderiv_exact A B η hS act ha eA eB hA hB hv,
    exact_transition A B η hS act ha eA eB hA hB hv]
  exact PhaseFiberTransitionDerivative.parametrization_tangent_square
    f g u (innerSL ℂ ψ₁) (innerSL ℂ ψ₂) A.chart B.chart A.chart_eq B.chart_eq
    A.inverse_smooth B.inverse_smooth η hS
    ((exact_overlap A B η hS act ha eA eB hA hB) ▸ hv)

end IndexTheory.Index.RegularQuotientTransitionDerivative
#lint- only unusedArguments simpNF checkType synTaut
