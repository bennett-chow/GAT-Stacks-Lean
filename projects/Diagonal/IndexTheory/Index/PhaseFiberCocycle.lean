import IndexTheory.Index.PhaseFiberTransition
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.PhaseFiberCocycle
open Set Topology
open scoped ContDiff
open SplitSubmersionLevelSet CirclePhaseSlice PhysicalPhaseTransition PhaseFiberTransition

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {D₁ D₂ : (P × E) →L[ℝ] ((F × ℝ) × Z)}
  {R₁ R₂ : ((F × ℝ) × Z) →L[ℝ] P × E}
  {h₁ : D₁.comp R₁=ContinuousLinearMap.id ℝ ((F × ℝ) × Z)}
  {h₂ : D₂.comp R₂=ContinuousLinearMap.id ℝ ((F × ℝ) × Z)}
  (f : P × E → F) (g : P × E → Z) (u : E) (ℓ m : E →L[ℂ] ℂ)
  (e₁ : OpenPartialHomeomorph (P × E) (D₁.ker × ((F × ℝ) × Z)))
  (e₂ : OpenPartialHomeomorph (P × E) (D₂.ker × ((F × ℝ) × Z)))
  (he₁ : (e₁ : (P × E) → D₁.ker × ((F × ℝ) × Z))=
    coordinateMap D₁ R₁ h₁ (phaseEquation f g u ℓ))
  (he₂ : (e₂ : (P × E) → D₂.ker × ((F × ℝ) × Z))=
    coordinateMap D₂ R₂ h₂ (phaseEquation f g u m))
  (η : Z)
  (hS : ∀ z x, (f (UniversalCircle4.shiftCircle u z x)=0 ∧
    g (UniversalCircle4.shiftCircle u z x)=η) ↔ (f x=0 ∧ g x=η))

include he₁ he₂ hS in
/-- The exact different-phase coordinate changes satisfy the cocycle identity;
the third projection is on its own original inherited kernel. -/
theorem transition_cocycle (n : E →L[ℂ] ℂ)
    (D₃ : (P × E) →L[ℝ] ((F × ℝ) × Z))
    (R₃ : ((F × ℝ) × Z) →L[ℝ] P × E)
    (h₃ : D₃.comp R₃=ContinuousLinearMap.id ℝ ((F × ℝ) × Z))
    {v : D₁.ker} (hv : v ∈ overlap u m e₁ e₂ η) :
    PhaseFiberTransition.transition u n D₃ R₃ h₃ e₂ η
      (PhaseFiberTransition.transition u m D₂ R₂ h₂ e₁ η v)=
      PhaseFiberTransition.transition u n D₃ R₃ h₃ e₁ η v := by
  change kernelProjection D₃ R₃ h₃
    (normalize u n (parametrization e₂ ((0,0),η)
      (PhaseFiberTransition.transition u m D₂ R₂ h₂ e₁ η v)))=_
  rw [parametrization_transition f g u ℓ m e₁ e₂ he₁ he₂ η hS hv,
    normalize_normalize u n m hv.2.1]
  rfl

/-- The genuine chart representative on the original joint physical fiber. -/
def fiberPoint (v : parameterDomain e₁ ((0,0),η)) :
    {x : P × E // f x=0 ∧ g x=η} :=
  ⟨parametrization e₁ ((0,0),η) v,
    congrArg (fun y => y.1.1) (parametrization_equation e₁ he₁ ((0,0),η) v.property),
    congrArg Prod.snd (parametrization_equation e₁ he₁ ((0,0),η) v.property)⟩

/-- The coordinate transition identifies the SAME point of the original orbit
quotient, for the original physical circle action on the actual equation fiber. -/
theorem transition_same_orbit
    (a : MulAction Circle {x : P × E // f x=0 ∧ g x=η})
    (ha : ∀ (z : Circle) (x : {x : P × E // f x=0 ∧ g x=η}),
      (@SMul.smul Circle _ a.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val)
    {v : D₁.ker} (hv : v ∈ overlap u m e₁ e₂ η) :
    @Quotient.mk {x : P × E // f x=0 ∧ g x=η} (@MulAction.orbitRel Circle _ _ a)
      (fiberPoint f g u m e₂ he₂ η
        ⟨PhaseFiberTransition.transition u m D₂ R₂ h₂ e₁ η v,
          transition_mem f g u ℓ m e₁ e₂ he₁ he₂ η hS hv⟩)=
    @Quotient.mk {x : P × E // f x=0 ∧ g x=η} (@MulAction.orbitRel Circle _ _ a)
      (fiberPoint f g u ℓ e₁ he₁ η ⟨v,hv.1⟩) := by
  let := a
  apply Quotient.sound
  refine ⟨(phase ⟨m (u+(parametrization e₁ ((0,0),η) v).2),hv.2.1⟩)⁻¹,?_⟩
  apply Subtype.ext
  exact (ha _ _).trans
    (parametrization_transition_eq_shift f g u ℓ m e₁ e₂ he₁ he₂ η hS hv).symm

end IndexTheory.Index.PhaseFiberCocycle
#lint- only unusedArguments simpNF synTaut
