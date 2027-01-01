import IndexTheory.Index.PhaseFiberTangentCoordinates
import Mathlib.Tactic.Linter

/-! Identify the actual phase-coordinate derivative with the original
normalization kernel equivalence, through actual chart tangent coordinates. -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.PhaseFiberKernelTransport
open Set Topology
open scoped ContDiff
open SplitSubmersionLevelSet PhaseFiberTransition RegularPhaseSlice
open PhaseEquationKernelOrder PhaseFiberTangentCoordinates

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem joined_contDiff (f : P × E → F) (g : P × E → Z)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (η : Z) :
    ContDiff ℝ ∞ (joined f g η) :=
  hf.prodMk (hg.sub contDiff_const)

def retarget (f : P × E → F) (g : P × E → Z) (η : Z) (ℓ : E →L[ℂ] ℂ)
    {x y : P × E} (hxy : x = y) :
    ((fderiv ℝ (joined f g η) x).prod (phaseFunctional ℓ)).ker ≃L[ℝ]
      ((fderiv ℝ (joined f g η) y).prod (phaseFunctional ℓ)).ker :=
  (LinearIsometryEquiv.ofEq _ _
    (congrArg (fun z => ((fderiv ℝ (joined f g η) z).prod (phaseFunctional ℓ)).ker)
      hxy)).toContinuousLinearEquiv

theorem retarget_coe (f : P × E → F) (g : P × E → Z) (η : Z) (ℓ : E →L[ℂ] ℂ)
    {x y : P × E} (hxy : x = y)
    (v : ((fderiv ℝ (joined f g η) x).prod (phaseFunctional ℓ)).ker) :
    (retarget f g η ℓ hxy v).val = v.val := rfl

variable (f : P × E → F) (g : P × E → Z)
  (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (u : E) (ℓ m : E →L[ℂ] ℂ)
  {D₁ D₂ : (P × E) →L[ℝ] ((F × ℝ) × Z)}
  {R₁ R₂ : ((F × ℝ) × Z) →L[ℝ] P × E}
  {h₁ : D₁.comp R₁ = ContinuousLinearMap.id ℝ ((F × ℝ) × Z)}
  {h₂ : D₂.comp R₂ = ContinuousLinearMap.id ℝ ((F × ℝ) × Z)}
  (e₁ : OpenPartialHomeomorph (P × E) (D₁.ker × ((F × ℝ) × Z)))
  (e₂ : OpenPartialHomeomorph (P × E) (D₂.ker × ((F × ℝ) × Z)))
  (he₁ : (e₁ : (P × E) → D₁.ker × ((F × ℝ) × Z)) =
    coordinateMap D₁ R₁ h₁ (PhaseFiberTransition.phaseEquation f g u ℓ))
  (he₂ : (e₂ : (P × E) → D₂.ker × ((F × ℝ) × Z)) =
    coordinateMap D₂ R₂ h₂ (PhaseFiberTransition.phaseEquation f g u m))
  (hei₁ : ContDiffOn ℝ ∞ e₁.symm e₁.target)
  (hei₂ : ContDiffOn ℝ ∞ e₂.symm e₂.target) (η : Z)
  (hS : ∀ z x, (f (UniversalCircle4.shiftCircle u z x) = 0 ∧
    g (UniversalCircle4.shiftCircle u z x) = η) ↔ (f x = 0 ∧ g x = η))
  {v : D₁.ker} (hv : v ∈ overlap u m e₁ e₂ η)

def targetCoordinates : D₂.ker ≃L[ℝ]
    ((fderiv ℝ (joined f g η)
      (PhysicalPhaseTransition.normalize u m (parametrization e₁ ((0,0),η) v))).prod
      (phaseFunctional m)).ker :=
  (tangentCoordinates f g hf hg u m e₂ he₂ hei₂ η
    (transition_mem f g u ℓ m e₁ e₂ he₁ he₂ η hS hv)).trans
    (retarget f g η m
      (parametrization_transition f g u ℓ m e₁ e₂ he₁ he₂ η hS hv))

theorem targetCoordinates_coe (w : D₂.ker) :
    (targetCoordinates f g hf hg u ℓ m e₁ e₂ he₁ he₂ hei₂ η hS hv w).val =
      fderiv ℝ (parametrization e₂ ((0,0),η)) (transition u m D₂ R₂ h₂ e₁ η v) w := rfl

omit hf hg hei₁ hei₂ hS [IsScalarTower ℝ ℂ E] in
include he₁ hv in
theorem joined_zero :
    joined f g η (parametrization e₁ ((0,0),η) v) = 0 := by
  have h := parametrization_equation e₁ he₁ ((0,0),η) hv.1
  exact Prod.ext (congrArg (fun y => y.1.1) h)
    (sub_eq_zero.mpr (congrArg Prod.snd h))

variable (U : Circle →* (F × Z) ≃ₗᵢ[ℝ] (F × Z))
  (heq : ∀ (z : Circle) (x : P × E),
    joined f g η (UniversalCircle4.shiftCircle u z x) = U z (joined f g η x))
  (hpos₁ : e₁.source ⊆ {x | 0 < (ℓ (u+x.2)).re})

def normalizationKernelEquiv :
    ((fderiv ℝ (joined f g η) (parametrization e₁ ((0,0),η) v)).prod
      (phaseFunctional ℓ)).ker ≃L[ℝ]
    ((fderiv ℝ (joined f g η)
      (PhysicalPhaseTransition.normalize u m (parametrization e₁ ((0,0),η) v))).prod
      (phaseFunctional m)).ker :=
  PhysicalNormalizationKernelTransport.corrected (joined f g η)
    ((joined_contDiff f g hf hg η).differentiable (by simp)) u U heq ℓ m
    (parametrization e₁ ((0,0),η) v)
    (joined_zero f g u ℓ m e₁ e₂ he₁ η hv) (hpos₁ (e₁.map_target hv.1)) hv.2.1

def coordinateEquiv : D₁.ker ≃L[ℝ] D₂.ker :=
  ((tangentCoordinates f g hf hg u ℓ e₁ he₁ hei₁ η hv.1).trans
    (normalizationKernelEquiv f g hf hg u ℓ m e₁ e₂ he₁ η hv U heq hpos₁)).trans
    (targetCoordinates f g hf hg u ℓ m e₁ e₂ he₁ he₂ hei₂ η hS hv).symm

/-- The actual normalization derivative intertwines the actual tangent
coordinates, including the explicit equation-order equivalence. -/
theorem tangent_square (w : D₁.ker) :
    targetCoordinates f g hf hg u ℓ m e₁ e₂ he₁ he₂ hei₂ η hS hv
        (fderiv ℝ (transition u m D₂ R₂ h₂ e₁ η) v w) =
      normalizationKernelEquiv f g hf hg u ℓ m e₁ e₂ he₁ η hv U heq hpos₁
        (tangentCoordinates f g hf hg u ℓ e₁ he₁ hei₁ η hv.1 w) := by
  apply Subtype.ext
  rw [targetCoordinates_coe]
  change _ = (PhysicalNormalizationKernelTransport.corrected _ _ _ _ _ _ _ _ _ _ _ _).val
  rw [PhysicalNormalizationKernelTransport.corrected_eq_fderiv, tangentCoordinates_coe]
  exact congrArg (fun T : D₁.ker →L[ℝ] (P × E) => T w)
    (PhaseFiberTransitionDerivative.parametrization_tangent_square
      f g u ℓ m e₁ e₂ he₁ he₂ hei₁ hei₂ η hS hv)

/-- The derivative of the actual coordinate change is exactly this bounded
linear equivalence, so invertibility is a proved conclusion on the full overlap. -/
theorem fderiv_eq_coordinateEquiv :
    fderiv ℝ (transition u m D₂ R₂ h₂ e₁ η) v =
      (coordinateEquiv f g hf hg u ℓ m e₁ e₂ he₁ he₂ hei₁ hei₂ η hS hv U heq hpos₁).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro w
  apply (targetCoordinates f g hf hg u ℓ m e₁ e₂ he₁ he₂ hei₂ η hS hv).injective
  change _ = (targetCoordinates f g hf hg u ℓ m e₁ e₂ he₁ he₂ hei₂ η hS hv)
    ((targetCoordinates f g hf hg u ℓ m e₁ e₂ he₁ he₂ hei₂ η hS hv).symm
      (normalizationKernelEquiv f g hf hg u ℓ m e₁ e₂ he₁ η hv U heq hpos₁
        (tangentCoordinates f g hf hg u ℓ e₁ he₁ hei₁ η hv.1 w)))
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact tangent_square f g hf hg u ℓ m e₁ e₂ he₁ he₂ hei₁ hei₂ η hS hv U heq hpos₁ w

end IndexTheory.Index.PhaseFiberKernelTransport
#lint- only unusedArguments simpNF checkType synTaut
