import IndexTheory.Index.PhysicalNormalizationTransport
import IndexTheory.Index.PhaseFiberTransition
import Mathlib.Tactic.Linter

/-! Differentiate the actual change of physical representative on its entire
open overlap. All kernels retain their original inherited normed structures. -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.PhaseFiberTransitionDerivative
open Set Topology Filter
open scoped ContDiff
open SplitSubmersionLevelSet PhaseFiberTransition

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {D₁ D₂ : (P × E) →L[ℝ] ((F × ℝ) × Z)}
  {R₁ R₂ : ((F × ℝ) × Z) →L[ℝ] P × E}
  {h₁ : D₁.comp R₁ = ContinuousLinearMap.id ℝ ((F × ℝ) × Z)}
  {h₂ : D₂.comp R₂ = ContinuousLinearMap.id ℝ ((F × ℝ) × Z)}

/-- The full derivative of the original coordinate formula. -/
theorem fderiv_transition (u : E) (m : E →L[ℂ] ℂ)
    (e₁ : OpenPartialHomeomorph (P × E) (D₁.ker × ((F × ℝ) × Z)))
    (e₂ : OpenPartialHomeomorph (P × E) (D₂.ker × ((F × ℝ) × Z)))
    (hei₁ : ContDiffOn ℝ ∞ e₁.symm e₁.target) (η : Z)
    {v : D₁.ker} (hv : v ∈ overlap u m e₁ e₂ η) :
    fderiv ℝ (transition u m D₂ R₂ h₂ e₁ η) v =
      (kernelProjection D₂ R₂ h₂).comp
        ((fderiv ℝ (PhysicalPhaseTransition.normalize u m)
          (parametrization e₁ ((0,0),η) v)).comp
          (fderiv ℝ (parametrization e₁ ((0,0),η)) v)) := by
  have hp := ((contDiffOn_parametrization e₁ hei₁ ((0,0),η)).contDiffAt
    ((isOpen_parameterDomain e₁ ((0,0),η)).mem_nhds hv.1)).differentiableAt (by simp)
  have hn := (PhysicalPhaseTransition.normalize_contDiffAt u m hv.2.1).differentiableAt
    (by simp)
  exact ((kernelProjection D₂ R₂ h₂).hasFDerivAt.comp v
    (hn.hasFDerivAt.comp v hp.hasFDerivAt)).fderiv

/-- The actual coordinate derivative commutes with both actual level
parametrizations and the derivative of physical normalization. The identity
holds at every point of the full overlap, not just at chart centers. -/
theorem parametrization_tangent_square
    (f : P × E → F) (g : P × E → Z) (u : E) (ℓ m : E →L[ℂ] ℂ)
    (e₁ : OpenPartialHomeomorph (P × E) (D₁.ker × ((F × ℝ) × Z)))
    (e₂ : OpenPartialHomeomorph (P × E) (D₂.ker × ((F × ℝ) × Z)))
    (he₁ : (e₁ : (P × E) → D₁.ker × ((F × ℝ) × Z)) =
      coordinateMap D₁ R₁ h₁ (phaseEquation f g u ℓ))
    (he₂ : (e₂ : (P × E) → D₂.ker × ((F × ℝ) × Z)) =
      coordinateMap D₂ R₂ h₂ (phaseEquation f g u m))
    (hei₁ : ContDiffOn ℝ ∞ e₁.symm e₁.target)
    (hei₂ : ContDiffOn ℝ ∞ e₂.symm e₂.target) (η : Z)
    (hS : ∀ z x, (f (UniversalCircle4.shiftCircle u z x) = 0 ∧
      g (UniversalCircle4.shiftCircle u z x) = η) ↔ (f x = 0 ∧ g x = η))
    {v : D₁.ker} (hv : v ∈ overlap u m e₁ e₂ η) :
    (fderiv ℝ (parametrization e₂ ((0,0),η))
        (transition u m D₂ R₂ h₂ e₁ η v)).comp
        (fderiv ℝ (transition u m D₂ R₂ h₂ e₁ η) v) =
      (fderiv ℝ (PhysicalPhaseTransition.normalize u m)
        (parametrization e₁ ((0,0),η) v)).comp
        (fderiv ℝ (parametrization e₁ ((0,0),η)) v) := by
  have hp₁ := ((contDiffOn_parametrization e₁ hei₁ ((0,0),η)).contDiffAt
    ((isOpen_parameterDomain e₁ ((0,0),η)).mem_nhds hv.1)).differentiableAt (by simp)
  have hv₂ := transition_mem f g u ℓ m e₁ e₂ he₁ he₂ η hS hv
  have hp₂ := ((contDiffOn_parametrization e₂ hei₂ ((0,0),η)).contDiffAt
    ((isOpen_parameterDomain e₂ ((0,0),η)).mem_nhds hv₂)).differentiableAt (by simp)
  have ht := ((contDiffOn_transition u m D₂ R₂ h₂ e₁ e₂ hei₁ η).contDiffAt
    ((isOpen_overlap u m e₁ e₂ hei₁ η).mem_nhds hv)).differentiableAt (by simp)
  have hn := (PhysicalPhaseTransition.normalize_contDiffAt u m hv.2.1).differentiableAt
    (by simp)
  have hevent :
      (fun w => parametrization e₂ ((0,0),η) (transition u m D₂ R₂ h₂ e₁ η w)) =ᶠ[𝓝 v]
      (fun w => PhysicalPhaseTransition.normalize u m (parametrization e₁ ((0,0),η) w)) := by
    filter_upwards [(isOpen_overlap u m e₁ e₂ hei₁ η).mem_nhds hv] with w hw
    exact parametrization_transition f g u ℓ m e₁ e₂ he₁ he₂ η hS hw
  exact (hp₂.hasFDerivAt.comp v ht.hasFDerivAt).unique
    ((hn.hasFDerivAt.comp v hp₁.hasFDerivAt).congr_of_eventuallyEq hevent)

end IndexTheory.Index.PhaseFiberTransitionDerivative
#lint- only unusedArguments simpNF checkType synTaut
