import IndexTheory.Index.PhaseFiberKernelTransport
import IndexTheory.Index.ActualNormalizationOrientationConsumer
import IndexTheory.Index.StableOrientationChoice
import Mathlib.Tactic.Linter

/-! The actual phase chart derivative preserves the orientations obtained
from the original equation kernels and original physical orbit directions. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.ActualPhaseCoordinateOrientationConsumer
open Set Topology
open scoped ContDiff
open SplitSubmersionLevelSet PhaseFiberTransition RegularPhaseSlice CirclePhaseSlice
open PhaseEquationKernelOrder PhaseFiberTangentCoordinates PhaseFiberKernelTransport
open PhysicalNormalizationTransport PhysicalEquivariantDerivative

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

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

  (U : Circle →* (F × Z) ≃ₗᵢ[ℝ] (F × Z))
  (heq : ∀ (z : Circle) (x : P × E),
    joined f g η (UniversalCircle4.shiftCircle u z x) = U z (joined f g η x))
  (hpos₁ : e₁.source ⊆ {x | 0 < (ℓ (u+x.2)).re})

theorem actual_phase_coordinate_derivative_oriented :
    let x := parametrization e₁ ((0,0),η) v
    let y := PhysicalPhaseTransition.normalize u m x
    let H := joined f g η
    let hd := (joined_contDiff f g hf hg η).differentiable (by simp)
    let hx : H x = 0 := joined_zero f g u ℓ m e₁ e₂ he₁ η hv
    let hℓ : 0 < (ℓ (u+x.2)).re := hpos₁ (e₁.map_target hv.1)
    let hm : m (u+x.2) ≠ 0 := hv.2.1
    ∀ {ιK ιA : Type*} [Fintype ιK] [DecidableEq ιK] [Fintype ιA] [DecidableEq ιA]
      (b : Module.Basis ιK ℝ ((fderiv ℝ H x).prod (phaseFunctional ℓ)).ker)
      (b' : Module.Basis ιK ℝ ((fderiv ℝ H y).prod (phaseFunctional m)).ker)
      (σ : Fin 1 ⊕ ιK ≃ ιA)
      (o : Orientation ℝ (fderiv ℝ H x).ker ιA)
      (o' : Orientation ℝ (fderiv ℝ H y).ker ιA),
      Orientation.map ιA
        (RegularKernelOrientationTransport.kernelEquiv (fderiv ℝ H x) (fderiv ℝ H y)
          (rotation (phase ⟨m (u+x.2),hm⟩)⁻¹)
          (U (phase ⟨m (u+x.2),hm⟩)⁻¹).toContinuousLinearEquiv
          (derivative_normalized H hd u U heq m hm)).toLinearEquiv o = o' →
      let wx := orbitVector (x.1,u+x.2)
      let wy := orbitVector (y.1,u+y.2)
      let hwx : fderiv ℝ H x wx = 0 := orbit_tangent H u (hd x) hx U heq
      let hy : H y = 0 := by
        change joined f g η (PhysicalPhaseTransition.normalize u m x) = 0
        rw [PhysicalPhaseTransition.normalize_eq_shift u m hm,heq]
        change U _ (H x) = 0
        rw [hx,map_zero]
      let hwy : fderiv ℝ H y wy = 0 := orbit_tangent H u (hd y) hy U heq
      let hl : phaseFunctional ℓ wx ≠ 0 := by
        rw [phaseFunctional_orbitVector]; exact ne_of_gt hℓ
      let hm' : phaseFunctional m wy ≠ 0 := by
        rw [phaseFunctional_orbitVector]; exact ne_of_gt (normalized_positive u m hm).2
      let ox := OrbitPhaseOrientation.orientation (fderiv ℝ H x)
        (phaseFunctional ℓ) wx hwx hl b σ o
      let oy := OrbitPhaseOrientation.orientation (fderiv ℝ H y)
        (phaseFunctional m) wy hwy hm' b' σ o'
      let c₁ := tangentCoordinates f g hf hg u ℓ e₁ he₁ hei₁ η hv.1
      let c₂ := targetCoordinates f g hf hg u ℓ m e₁ e₂ he₁ he₂ hei₂ η hS hv
      ∃ T : D₁.ker ≃L[ℝ] D₂.ker,
        fderiv ℝ (transition u m D₂ R₂ h₂ e₁ η) v = T.toContinuousLinearMap ∧
        Orientation.map ιK T.toLinearEquiv
          (Orientation.map ιK c₁.symm.toLinearEquiv ox) =
            Orientation.map ιK c₂.symm.toLinearEquiv oy := by
  intro x y H hd hx hℓ hm ιK ιA _ _ _ _ b b' σ o o' ho wx wy hwx hy hwy hl hm' ox oy c₁ c₂
  let K := normalizationKernelEquiv f g hf hg u ℓ m e₁ e₂ he₁ η hv U heq hpos₁
  have hk : Orientation.map ιK K.toLinearEquiv ox = oy :=
    (ActualNormalizationOrientationConsumer.actual_normalization_preserves_orientation
      H hd u U heq ℓ m x hx hℓ hm b b' σ o o' ho).2
  refine ⟨coordinateEquiv f g hf hg u ℓ m e₁ e₂ he₁ he₂ hei₁ hei₂ η hS hv U heq hpos₁,
    fderiv_eq_coordinateEquiv f g hf hg u ℓ m e₁ e₂ he₁ he₂ hei₁ hei₂ η hS hv U heq hpos₁,?_⟩
  change Orientation.map ιK ((c₁.toLinearEquiv.trans K.toLinearEquiv).trans c₂.symm.toLinearEquiv)
    (Orientation.map ιK c₁.symm.toLinearEquiv ox) =
      Orientation.map ιK c₂.symm.toLinearEquiv oy
  rw [← StableOrientationChoice.orientation_map_trans,
    ← StableOrientationChoice.orientation_map_trans]
  change Orientation.map ιK c₂.symm.toLinearEquiv
    (Orientation.map ιK K.toLinearEquiv
      ((Orientation.map ιK c₁.toLinearEquiv)
        ((Orientation.map ιK c₁.toLinearEquiv).symm ox))) = _
  rw [Equiv.apply_symm_apply,hk]

end IndexTheory.Index.ActualPhaseCoordinateOrientationConsumer
#lint- only unusedArguments simpNF checkType synTaut
