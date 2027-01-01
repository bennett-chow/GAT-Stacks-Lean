import IndexTheory.Index.ActualPhaseCoordinateOrientationConsumer
import IndexTheory.Index.RegularQuotientTransitionDerivative
import Mathlib.Tactic.Linter

/-! Orientation of the actual quotient transition derivative, with original
physical equation-kernel equivariance as the remaining orientation input. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.ActualQuotientOrientationConsumer
open Set Topology
open scoped ContDiff
open RegularFiberQuotientPatch RegularFiberQuotientCompatibility PositivePhaseChartData
open SplitSubmersionLevelSet UniversalPhaseSlice4 RegularPhaseSlice CirclePhaseSlice
open PhaseEquationKernelOrder PhaseFiberTangentCoordinates PhaseFiberKernelTransport
open PhysicalNormalizationTransport PhysicalEquivariantDerivative

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {f : P × E → F} {g : P × E → Z} {u ψ₁ ψ₂ : E} {a₁ a₂ : P × E}
  (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
  (A : Data f g u ψ₁ a₁) (B : Data f g u ψ₂ a₂) (η : Z)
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
  (U : Circle →* (F × Z) ≃ₗᵢ[ℝ] (F × Z))
  (heq : ∀ (z : Circle) (x : P × E),
    joined f g η (UniversalCircle4.shiftCircle u z x) = U z (joined f g η x))
  {v : (derivative f g u ψ₁ a₁).ker} (hvq : v ∈ (eA.symm.trans eB).source)

theorem actual_quotient_derivative_oriented :
    let hv : v ∈ PhaseFiberTransition.overlap u (innerSL ℂ ψ₂) A.chart B.chart η :=
      (exact_overlap A B η hS act ha eA eB hA hB) ▸ hvq
    let x := parametrization A.chart ((0,0),η) v
    let y := PhysicalPhaseTransition.normalize u (innerSL ℂ ψ₂) x
    let H := joined f g η
    let hd := (joined_contDiff f g hf hg η).differentiable (by simp)
    let hx : H x = 0 := joined_zero f g u (innerSL ℂ ψ₁) (innerSL ℂ ψ₂) A.chart B.chart A.chart_eq η hv
    let hℓ : 0 < ((innerSL ℂ ψ₁) (u+x.2)).re := A.source_positive (A.chart.map_target hv.1)
    let hm : (innerSL ℂ ψ₂) (u+x.2) ≠ 0 := hv.2.1
    ∀ {ιK ιA : Type*} [Fintype ιK] [DecidableEq ιK] [Fintype ιA] [DecidableEq ιA]
      (b : Module.Basis ιK ℝ ((fderiv ℝ H x).prod (phaseFunctional (innerSL ℂ ψ₁))).ker)
      (b' : Module.Basis ιK ℝ ((fderiv ℝ H y).prod (phaseFunctional (innerSL ℂ ψ₂))).ker)
      (σ : Fin 1 ⊕ ιK ≃ ιA)
      (o : Orientation ℝ (fderiv ℝ H x).ker ιA)
      (o' : Orientation ℝ (fderiv ℝ H y).ker ιA),
      Orientation.map ιA
        (RegularKernelOrientationTransport.kernelEquiv (fderiv ℝ H x) (fderiv ℝ H y)
          (rotation (phase ⟨(innerSL ℂ ψ₂) (u+x.2),hm⟩)⁻¹)
          (U (phase ⟨(innerSL ℂ ψ₂) (u+x.2),hm⟩)⁻¹).toContinuousLinearEquiv
          (derivative_normalized H hd u U heq (innerSL ℂ ψ₂) hm)).toLinearEquiv o = o' →
      let wx := orbitVector (x.1,u+x.2)
      let wy := orbitVector (y.1,u+y.2)
      let hwx : fderiv ℝ H x wx = 0 := orbit_tangent H u (hd x) hx U heq
      let hy : H y = 0 := by
        change joined f g η (PhysicalPhaseTransition.normalize u (innerSL ℂ ψ₂) x) = 0
        rw [PhysicalPhaseTransition.normalize_eq_shift u (innerSL ℂ ψ₂) hm,heq]
        change U _ (H x) = 0
        rw [hx,map_zero]
      let hwy : fderiv ℝ H y wy = 0 := orbit_tangent H u (hd y) hy U heq
      let hl : phaseFunctional (innerSL ℂ ψ₁) wx ≠ 0 := by
        rw [phaseFunctional_orbitVector]; exact ne_of_gt hℓ
      let hm' : phaseFunctional (innerSL ℂ ψ₂) wy ≠ 0 := by
        rw [phaseFunctional_orbitVector]; exact ne_of_gt (normalized_positive u (innerSL ℂ ψ₂) hm).2
      let ox := OrbitPhaseOrientation.orientation (fderiv ℝ H x)
        (phaseFunctional (innerSL ℂ ψ₁)) wx hwx hl b σ o
      let oy := OrbitPhaseOrientation.orientation (fderiv ℝ H y)
        (phaseFunctional (innerSL ℂ ψ₂)) wy hwy hm' b' σ o'
      let c₁ := tangentCoordinates f g hf hg u (innerSL ℂ ψ₁) A.chart A.chart_eq A.inverse_smooth η hv.1
      let c₂ := targetCoordinates f g hf hg u (innerSL ℂ ψ₁) (innerSL ℂ ψ₂) A.chart B.chart A.chart_eq B.chart_eq B.inverse_smooth η hS hv
      ∃ T : (derivative f g u ψ₁ a₁).ker ≃L[ℝ] (derivative f g u ψ₂ a₂).ker,
        fderiv ℝ (eA.symm.trans eB) v = T.toContinuousLinearMap ∧
        Orientation.map ιK T.toLinearEquiv
          (Orientation.map ιK c₁.symm.toLinearEquiv ox) =
            Orientation.map ιK c₂.symm.toLinearEquiv oy := by
  intro hv x y H hd hx hℓ hm ιK ιA _ _ _ _ b b' σ o o' ho wx wy hwx hy hwy hl hm' ox oy c₁ c₂
  obtain ⟨T,hT,hO⟩ :=
    ActualPhaseCoordinateOrientationConsumer.actual_phase_coordinate_derivative_oriented
      f g hf hg u (innerSL ℂ ψ₁) (innerSL ℂ ψ₂)
      A.chart B.chart A.chart_eq B.chart_eq A.inverse_smooth B.inverse_smooth
      η hS hv U heq A.source_positive b b' σ o o' ho
  exact ⟨T,(RegularQuotientTransitionDerivative.fderiv_exact
    A B η hS act ha eA eB hA hB hvq).trans hT,hO⟩

end IndexTheory.Index.ActualQuotientOrientationConsumer
#lint- only unusedArguments simpNF checkType synTaut
