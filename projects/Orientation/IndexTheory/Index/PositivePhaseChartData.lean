import IndexTheory.Index.PhaseFiberCocycle
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.PositivePhaseChartData
open Set Topology
open scoped ContDiff
open SplitSubmersionLevelSet UniversalPhaseSlice4 UniversalPhaseSplit4

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The literal derivative of the original two equations and phase constraint. -/
def derivative (f : P × E → F) (g : P × E → Z) (u ψ : E) (a : P × E) :
    (P × E) →L[ℝ] ((F × ℝ) × Z) :=
  fderiv ℝ (fun x => (jointEquation f u ψ x,g x)) a

/-- An actual positive phase chart, with its genuine derivative kernel,
finite dimension, positive source and smooth inverse. This packages constructed
witnesses without postulating a quotient manifold or a replacement norm. -/
structure Data (f : P × E → F) (g : P × E → Z) (u ψ : E) (a : P × E) where
  rightInverse : ((F × ℝ) × Z) →L[ℝ] P × E
  comp_rightInverse : (derivative f g u ψ a).comp rightInverse =
    ContinuousLinearMap.id ℝ ((F × ℝ) × Z)
  finiteKernel : FiniteDimensional ℝ (derivative f g u ψ a).ker
  dimension : (Module.finrank ℝ (derivative f g u ψ a).ker : ℤ)=
    ((fderiv ℝ g a).comp (fderiv ℝ (jointEquation f u ψ) a).ker.subtypeL).toLinearMap.index
  chart : OpenPartialHomeomorph (P × E) ((derivative f g u ψ a).ker × ((F × ℝ) × Z))
  chart_eq : (chart : (P × E) → (derivative f g u ψ a).ker × ((F × ℝ) × Z))=
    coordinateMap (derivative f g u ψ a) rightInverse comp_rightInverse
      (fun x => (jointEquation f u ψ x,g x))
  center_mem : a ∈ chart.source
  center_phase : a ∈ phaseSliceSet f u (innerSL ℂ ψ)
  source_positive : chart.source ⊆ {x | 0 < ((innerSL ℂ ψ) (u+x.2)).re}
  inverse_smooth : ContDiffOn ℝ ∞ chart.symm chart.target

/-- The package is produced by the genuine regular-equation theorem. -/
theorem nonempty_data [CompleteSpace (P × E)]
    {f : P × E → F} {g : P × E → Z} (u ψ : E)
    (hJ : ContDiff ℝ ∞ (jointEquation f u ψ)) (hg : ContDiff ℝ ∞ g)
    {a : P × E} (ha : a ∈ phaseSliceSet f u (innerSL ℂ ψ))
    (R0 : (F × ℝ) →L[ℝ] P × E)
    (hR0 : (fderiv ℝ (jointEquation f u ψ) a).comp R0 =
      ContinuousLinearMap.id ℝ (F × ℝ))
    (hK : ((fderiv ℝ g a).comp (fderiv ℝ (jointEquation f u ψ) a).ker.subtypeL).IsFredholm)
    (honto : Function.Surjective
      ((fderiv ℝ g a).comp (fderiv ℝ (jointEquation f u ψ) a).ker.subtypeL)) :
    Nonempty (Data f g u ψ a) := by
  obtain ⟨R,hR,hfinite,hdim,e,he,hae,hpos,hei,_⟩ :=
    PositivePhaseFiberChart.exists_positive_phase_fiber_chart u ψ hJ hg ha R0 hR0 hK honto
  exact ⟨⟨R,hR,hfinite,hdim,e,he,hae,ha,hpos,hei⟩⟩

namespace Data
variable {f : P × E → F} {g : P × E → Z} {u ψ₁ ψ₂ : E} {a₁ a₂ : P × E}

/-- The packaged chart gives the literal positive phase-and-curvature fiber. -/
def fiberHomeomorph (A : Data f g u ψ₁ a₁) (η : Z) :
    {x : P × E // x ∈ A.chart.source ∧
      x ∈ phaseSliceSet f u (innerSL ℂ ψ₁) ∧ g x=η} ≃ₜ
      parameterDomain A.chart ((0,0),η) :=
  PositivePhaseFiberChart.phaseFiberHomeomorph u ψ₁ η A.chart A.chart_eq A.source_positive


/-- The actual center belongs to the actual zero-phase fiber parameter domain. -/
theorem center_mem_parameterDomain (A : Data f g u ψ₁ a₁) :
    kernelProjection (derivative f g u ψ₁ a₁) A.rightInverse A.comp_rightInverse a₁ ∈
      parameterDomain A.chart ((0,0),g a₁) := by
  have h := basePoint_mem_parameterDomain A.chart A.chart_eq A.center_mem
  have hz : jointEquation f u ψ₁ a₁=(0,0) := Prod.ext A.center_phase.1 A.center_phase.2.1
  change kernelProjection _ A.rightInverse A.comp_rightInverse a₁ ∈
    parameterDomain A.chart (jointEquation f u ψ₁ a₁,g a₁) at h
  rw [hz] at h
  exact h

variable [IsScalarTower ℝ ℂ E]

/-- The exact smooth change of phase between two actual finite-kernel charts. -/
def coordinateChange (A : Data f g u ψ₁ a₁) (B : Data f g u ψ₂ a₂) (η : Z)
    (hS : ∀ z x, (f (UniversalCircle4.shiftCircle u z x)=0 ∧
      g (UniversalCircle4.shiftCircle u z x)=η) ↔ (f x=0 ∧ g x=η)) :
    OpenPartialHomeomorph (derivative f g u ψ₁ a₁).ker (derivative f g u ψ₂ a₂).ker :=
  PhaseFiberTransition.phaseTransition f g u (innerSL ℂ ψ₁) (innerSL ℂ ψ₂)
    A.chart B.chart A.chart_eq B.chart_eq η hS
    A.source_positive B.source_positive A.inverse_smooth B.inverse_smooth

theorem coordinateChange_smooth (A : Data f g u ψ₁ a₁) (B : Data f g u ψ₂ a₂) (η : Z)
    (hS : ∀ z x, (f (UniversalCircle4.shiftCircle u z x)=0 ∧
      g (UniversalCircle4.shiftCircle u z x)=η) ↔ (f x=0 ∧ g x=η)) :
    ContDiffOn ℝ ∞ (coordinateChange A B η hS) (coordinateChange A B η hS).source ∧
    ContDiffOn ℝ ∞ (coordinateChange A B η hS).symm (coordinateChange A B η hS).target :=
  PhaseFiberTransition.phaseTransition_smooth f g u (innerSL ℂ ψ₁) (innerSL ℂ ψ₂)
    A.chart B.chart A.chart_eq B.chart_eq η hS
    A.source_positive B.source_positive A.inverse_smooth B.inverse_smooth

omit [IsScalarTower ℝ ℂ E] in
/-- Reconstructed representatives differ by the actual physical phase action. -/
theorem representative_eq_shift (A : Data f g u ψ₁ a₁) (B : Data f g u ψ₂ a₂) (η : Z)
    (hS : ∀ z x, (f (UniversalCircle4.shiftCircle u z x)=0 ∧
      g (UniversalCircle4.shiftCircle u z x)=η) ↔ (f x=0 ∧ g x=η))
    {v : (derivative f g u ψ₁ a₁).ker}
    (hv : v ∈ PhaseFiberTransition.overlap u (innerSL ℂ ψ₂) A.chart B.chart η) :
    parametrization B.chart ((0,0),η)
      (PhaseFiberTransition.transition u (innerSL ℂ ψ₂) (derivative f g u ψ₂ a₂)
        B.rightInverse B.comp_rightInverse A.chart η v)=
      UniversalCircle4.shiftCircle u
        (CirclePhaseSlice.phase ⟨(innerSL ℂ ψ₂) (u+(parametrization A.chart ((0,0),η) v).2),hv.2.1⟩)⁻¹
        (parametrization A.chart ((0,0),η) v) :=
  PhaseFiberTransition.parametrization_transition_eq_shift f g u (innerSL ℂ ψ₁) (innerSL ℂ ψ₂)
    A.chart B.chart A.chart_eq B.chart_eq η hS hv

/-- Compatibility means smoothness in both directions, exact normalized
representatives, and the actual three-chart coordinate cocycle. -/
def Compatible (A : Data f g u ψ₁ a₁) (B : Data f g u ψ₂ a₂) (η : Z)
    (hS : ∀ z x, (f (UniversalCircle4.shiftCircle u z x)=0 ∧
      g (UniversalCircle4.shiftCircle u z x)=η) ↔ (f x=0 ∧ g x=η)) : Prop :=
  let t := coordinateChange A B η hS
  ContDiffOn ℝ ∞ t t.source ∧ ContDiffOn ℝ ∞ t.symm t.target ∧
  (∀ v ∈ PhaseFiberTransition.overlap u (innerSL ℂ ψ₂) A.chart B.chart η,
    parametrization B.chart ((0,0),η)
      (PhaseFiberTransition.transition u (innerSL ℂ ψ₂) (derivative f g u ψ₂ a₂)
        B.rightInverse B.comp_rightInverse A.chart η v)=
      PhysicalPhaseTransition.normalize u (innerSL ℂ ψ₂) (parametrization A.chart ((0,0),η) v)) ∧
  ∀ (ψ₃ : E) (a₃ : P × E) (C : Data f g u ψ₃ a₃),
    ∀ v ∈ PhaseFiberTransition.overlap u (innerSL ℂ ψ₂) A.chart B.chart η,
      PhaseFiberTransition.transition u (innerSL ℂ ψ₃) (derivative f g u ψ₃ a₃)
        C.rightInverse C.comp_rightInverse B.chart η
        (PhaseFiberTransition.transition u (innerSL ℂ ψ₂) (derivative f g u ψ₂ a₂)
          B.rightInverse B.comp_rightInverse A.chart η v)=
      PhaseFiberTransition.transition u (innerSL ℂ ψ₃) (derivative f g u ψ₃ a₃)
        C.rightInverse C.comp_rightInverse A.chart η v

/-- The compatibility package is proved for the constructed charts, rather
than postulated as a smooth quotient atlas. -/
theorem compatible (A : Data f g u ψ₁ a₁) (B : Data f g u ψ₂ a₂) (η : Z)
    (hS : ∀ z x, (f (UniversalCircle4.shiftCircle u z x)=0 ∧
      g (UniversalCircle4.shiftCircle u z x)=η) ↔ (f x=0 ∧ g x=η)) :
    Compatible A B η hS := by
  have hs := coordinateChange_smooth A B η hS
  refine ⟨hs.1,hs.2,?_,?_⟩
  · intro v hv
    exact PhaseFiberTransition.parametrization_transition f g u (innerSL ℂ ψ₁) (innerSL ℂ ψ₂)
      A.chart B.chart A.chart_eq B.chart_eq η hS hv
  · intro ψ₃ a₃ C v hv
    exact PhaseFiberCocycle.transition_cocycle f g u (innerSL ℂ ψ₁) (innerSL ℂ ψ₂)
      A.chart B.chart A.chart_eq B.chart_eq η hS (innerSL ℂ ψ₃)
      (derivative f g u ψ₃ a₃) C.rightInverse C.comp_rightInverse hv

end Data
end IndexTheory.Index.PositivePhaseChartData
#lint- only unusedArguments simpNF synTaut
