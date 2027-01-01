import IndexTheory.Index.PhysicalEquivariantDerivative
import Mathlib.Tactic.Linter

/-! The actual derivative of physical normalization is the genuine bounded
phase-kernel equivalence, not merely a map with the same dimension or sign. -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.PhysicalNormalizationKernelTransport
open Set Topology
open RegularPhaseSlice CirclePhaseSlice PhysicalPhaseTransition
open PhysicalNormalizationDerivative PhysicalNormalizationTransport PhysicalEquivariantDerivative

variable {P E F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem normalized_orbit (u : E) (m : E →L[ℂ] ℂ) {x : P × E}
    (hm : m (u+x.2) ≠ 0) :
    rotation (phase ⟨m (u+x.2),hm⟩)⁻¹ (orbitVector (x.1,u+x.2)) =
      orbitVector ((PhysicalPhaseTransition.normalize u m x).1,
        u+(PhysicalPhaseTransition.normalize u m x).2) := by
  rw [rotation_orbit, ← normalize_eq_shift u m hm]

theorem normalized_transverse (u : E) (m : E →L[ℂ] ℂ) {x : P × E}
    (hm : m (u+x.2) ≠ 0) :
    phaseFunctional m
      (rotation (phase ⟨m (u+x.2),hm⟩)⁻¹ (orbitVector (x.1,u+x.2))) ≠ 0 := by
  rw [normalized_orbit, phaseFunctional_orbitVector]
  exact ne_of_gt (normalized_positive u m hm).2

variable (f : P × E → F) (hf : Differentiable ℝ f) (u : E)
  (U : Circle →* F ≃ₗᵢ[ℝ] F)
  (heq : ∀ (z : Circle) (y : P × E), f (UniversalCircle4.shiftCircle u z y) = U z (f y))
  (ℓ m : E →L[ℂ] ℂ) (x : P × E) (hzero : f x = 0)
  (hℓ : 0 < (ℓ (u+x.2)).re) (hm : m (u+x.2) ≠ 0)

def corrected :
    ((fderiv ℝ f x).prod (phaseFunctional ℓ)).ker ≃L[ℝ]
      ((fderiv ℝ f (PhysicalPhaseTransition.normalize u m x)).prod (phaseFunctional m)).ker :=
  OrbitPhaseTransport.correctedEquiv
    (fderiv ℝ f x) (fderiv ℝ f (PhysicalPhaseTransition.normalize u m x))
    (rotation (phase ⟨m (u+x.2),hm⟩)⁻¹)
    (U (phase ⟨m (u+x.2),hm⟩)⁻¹).toContinuousLinearEquiv
    (derivative_normalized f hf u U heq m hm)
    (phaseFunctional ℓ) (phaseFunctional m) (orbitVector (x.1,u+x.2))
    (orbit_tangent f u (hf x) hzero U heq)
    (by rw [phaseFunctional_orbitVector]; exact ne_of_gt hℓ)
    (normalized_transverse u m hm)

/-- Exact equality on every original tangent vector. -/
theorem corrected_eq_fderiv
    (v : ((fderiv ℝ f x).prod (phaseFunctional ℓ)).ker) :
    (corrected f hf u U heq ℓ m x hzero hℓ hm v).val =
      fderiv ℝ (PhysicalPhaseTransition.normalize u m) x v.val := by
  unfold corrected
  rw [OrbitPhaseTransport.correctedEquiv_apply, fderiv_normalize u m hm]
  change rotation (phase ⟨m (u+x.2),hm⟩)⁻¹ v.val -
      (phaseFunctional m (rotation (phase ⟨m (u+x.2),hm⟩)⁻¹ v.val) /
        phaseFunctional m (rotation (phase ⟨m (u+x.2),hm⟩)⁻¹ (orbitVector (x.1,u+x.2)))) •
        rotation (phase ⟨m (u+x.2),hm⟩)⁻¹ (orbitVector (x.1,u+x.2)) = _
  rw [normalized_orbit]
  exact (OrbitPhaseKernelEquiv.phaseProjection_apply _ _ _).symm

/-- The derivative really takes the original phase kernel bijectively onto
the target phase kernel at the normalized physical representative. -/
theorem derivative_bijective :
    Function.Bijective (corrected f hf u U heq ℓ m x hzero hℓ hm) :=
  (corrected f hf u U heq ℓ m x hzero hℓ hm).bijective

end IndexTheory.Index.PhysicalNormalizationKernelTransport
#lint- only unusedArguments simpNF checkType synTaut
