import IndexTheory.Index.PhysicalNormalizationKernelTransport
import Mathlib.Tactic.Linter

/-! Actual nonlinear physical normalization consumes the previously proved
orientation transport. The remaining source-orientation equivariance is
explicit; the derivative identification is now a conclusion. -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.ActualNormalizationOrientationConsumer
open RegularPhaseSlice CirclePhaseSlice PhysicalPhaseTransition
open PhysicalNormalizationTransport PhysicalEquivariantDerivative
open PhysicalNormalizationKernelTransport

variable {P E F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem actual_normalization_preserves_orientation
    (f : P × E → F) (hf : Differentiable ℝ f) (u : E)
    (U : Circle →* F ≃ₗᵢ[ℝ] F)
    (heq : ∀ (z : Circle) (y : P × E), f (UniversalCircle4.shiftCircle u z y) = U z (f y))
    (ℓ m : E →L[ℂ] ℂ) (x : P × E) (hzero : f x = 0)
    (hℓ : 0 < (ℓ (u+x.2)).re) (hm : m (u+x.2) ≠ 0)
    {ιK ιA : Type*} [Fintype ιK] [DecidableEq ιK] [Fintype ιA] [DecidableEq ιA]
    (b : Module.Basis ιK ℝ ((fderiv ℝ f x).prod (phaseFunctional ℓ)).ker)
    (b' : Module.Basis ιK ℝ
      ((fderiv ℝ f (PhysicalPhaseTransition.normalize u m x)).prod (phaseFunctional m)).ker)
    (σ : Fin 1 ⊕ ιK ≃ ιA)
    (o : Orientation ℝ (fderiv ℝ f x).ker ιA)
    (o' : Orientation ℝ (fderiv ℝ f (PhysicalPhaseTransition.normalize u m x)).ker ιA)
    (ho : Orientation.map ιA
      (RegularKernelOrientationTransport.kernelEquiv
        (fderiv ℝ f x) (fderiv ℝ f (PhysicalPhaseTransition.normalize u m x))
        (rotation (phase ⟨m (u+x.2),hm⟩)⁻¹)
        (U (phase ⟨m (u+x.2),hm⟩)⁻¹).toContinuousLinearEquiv
        (derivative_normalized f hf u U heq m hm)).toLinearEquiv o = o') :
    let wx := orbitVector (x.1,u+x.2)
    let wy := orbitVector ((PhysicalPhaseTransition.normalize u m x).1,
      u+(PhysicalPhaseTransition.normalize u m x).2)
    let hwx : fderiv ℝ f x wx = 0 := orbit_tangent f u (hf x) hzero U heq
    let hyzero : f (PhysicalPhaseTransition.normalize u m x) = 0 := by
      rw [normalize_eq_shift u m hm,heq,hzero,map_zero]
    let hwy : fderiv ℝ f (PhysicalPhaseTransition.normalize u m x) wy = 0 :=
      orbit_tangent f u (hf _) hyzero U heq
    let hl : phaseFunctional ℓ wx ≠ 0 := by
      rw [phaseFunctional_orbitVector]; exact ne_of_gt hℓ
    let hm' : phaseFunctional m wy ≠ 0 := by
      rw [phaseFunctional_orbitVector]; exact ne_of_gt (normalized_positive u m hm).2
    (∀ v, (corrected f hf u U heq ℓ m x hzero hℓ hm v).val =
      fderiv ℝ (PhysicalPhaseTransition.normalize u m) x v.val) ∧
    Orientation.map ιK (corrected f hf u U heq ℓ m x hzero hℓ hm).toLinearEquiv
        (OrbitPhaseOrientation.orientation (fderiv ℝ f x) (phaseFunctional ℓ) wx hwx hl b σ o) =
      OrbitPhaseOrientation.orientation
        (fderiv ℝ f (PhysicalPhaseTransition.normalize u m x))
        (phaseFunctional m) wy hwy hm' b' σ o' := by
  intro wx wy hwx hyzero hwy hl hm'
  refine ⟨corrected_eq_fderiv f hf u U heq ℓ m x hzero hℓ hm,?_⟩
  have h := OrbitPhaseTransport.preserves_orientation
    (fderiv ℝ f x) (fderiv ℝ f (PhysicalPhaseTransition.normalize u m x))
    (rotation (phase ⟨m (u+x.2),hm⟩)⁻¹)
    (U (phase ⟨m (u+x.2),hm⟩)⁻¹).toContinuousLinearEquiv
    (derivative_normalized f hf u U heq m hm)
    (phaseFunctional ℓ) (phaseFunctional m) wx hwx hl
    (normalized_transverse u m hm) b b' σ o o' ho
  dsimp only [wx] at h
  simpa only [corrected, wx, wy, normalized_orbit u m hm] using h

end IndexTheory.Index.ActualNormalizationOrientationConsumer
#lint- only unusedArguments simpNF checkType synTaut
