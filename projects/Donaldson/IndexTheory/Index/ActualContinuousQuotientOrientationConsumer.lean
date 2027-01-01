import IndexTheory.Index.ActualQuotientOrientationConsumer
import IndexTheory.Index.ContinuousPhysicalKernelOrientation
import IndexTheory.Index.RegularQuotientTransitionDerivative
import Mathlib.Tactic.Linter

/-! Orient the actual whole quotient overlap from a continuous field on the
original equation fiber. Circle equivariance of that orientation is proved. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.ActualContinuousQuotientOrientationConsumer
open Set Topology Bundle
open GivenKernelOrientationSection ContinuousPhysicalKernelOrientation
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology
open scoped ContDiff
open RegularFiberQuotientPatch RegularFiberQuotientCompatibility PositivePhaseChartData
open SplitSubmersionLevelSet UniversalPhaseSlice4 RegularPhaseSlice CirclePhaseSlice
open PhaseEquationKernelOrder PhaseFiberTangentCoordinates PhaseFiberKernelTransport
open PhysicalNormalizationTransport PhysicalEquivariantDerivative

variable {P E F Z V κ : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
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
  (ZK : VectorBundleCore ℝ (equationFiber f g η) V κ)
  (eK : ∀ x : equationFiber f g η, V ≃L[ℝ] (fderiv ℝ (joined f g η) x.val).ker)
  (HK : ZK.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal
    (fun x : equationFiber f g η => fderiv ℝ (joined f g η) x.val))
  (hbase : ∀ z, (HK z).val.1 = z.1)
  (he : ∀ x w, (HK ⟨x,w⟩).val.2 = (eK x w : P × E))
  {n : ℕ} (hdim : Module.finrank ℝ V = n)
  (oK : ∀ x : equationFiber f g η, Orientation ℝ (fderiv ℝ (joined f g η) x.val).ker (Fin n))
  (hoK : Continuous (sectionRay
    (fun x : equationFiber f g η => fderiv ℝ (joined f g η) x.val) ZK eK hdim oK))
  {v : (derivative f g u ψ₁ a₁).ker} (hvq : v ∈ (eA.symm.trans eB).source)

include ZK eK HK hbase he hdim hoK
theorem actual_continuous_quotient_derivative_oriented :
    let hv : v ∈ PhaseFiberTransition.overlap u (innerSL ℂ ψ₂) A.chart B.chart η :=
      (exact_overlap A B η hS act ha eA eB hA hB) ▸ hvq
    let x := parametrization A.chart ((0,0),η) v
    let y := PhysicalPhaseTransition.normalize u (innerSL ℂ ψ₂) x
    let H := joined f g η
    let hd := (joined_contDiff f g hf hg η).differentiable (by simp)
    let hx : H x = 0 := joined_zero f g u (innerSL ℂ ψ₁) (innerSL ℂ ψ₂) A.chart B.chart A.chart_eq η hv
    let hℓ : 0 < ((innerSL ℂ ψ₁) (u+x.2)).re := A.source_positive (A.chart.map_target hv.1)
    let hm : (innerSL ℂ ψ₂) (u+x.2) ≠ 0 := hv.2.1
    let hK : ∀ (z : Circle) x, x ∈ equationFiber f g η →
        UniversalCircle4.shiftCircle u z x ∈ equationFiber f g η :=
      fun z x hx => (hS z x).mpr hx
    let xK : equationFiber f g η := ⟨x,by
      have hh : (f x,g x-η) = (0,0) := hx
      exact ⟨congrArg Prod.fst hh,sub_eq_zero.mp (congrArg Prod.snd hh)⟩⟩
    let yK := normalizedBase u (equationFiber f g η) hK (innerSL ℂ ψ₂) xK hm
    ∀ {ιK : Type*} [Fintype ιK] [DecidableEq ιK]
      (b : Module.Basis ιK ℝ ((fderiv ℝ H x).prod (phaseFunctional (innerSL ℂ ψ₁))).ker)
      (b' : Module.Basis ιK ℝ ((fderiv ℝ H y).prod (phaseFunctional (innerSL ℂ ψ₂))).ker)
      (σ : Fin 1 ⊕ ιK ≃ Fin n),
      let o := oK xK
      let o' := oK yK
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
  intro hv x y H hd hx hℓ hm hK xK yK ιK _ _ b b' σ o o' wx wy hwx hy hwy hl hm' ox oy c₁ c₂
  have ho := normalized_preserves_orientation H hd u U heq
    (equationFiber f g η) hK ZK eK HK hbase he hdim oK hoK
    (innerSL ℂ ψ₂) xK hm
  exact ActualQuotientOrientationConsumer.actual_quotient_derivative_oriented
    hf hg A B η hS act ha eA eB hA hB U heq hvq b b' σ o o' ho

end IndexTheory.Index.ActualContinuousQuotientOrientationConsumer
#lint- only unusedArguments simpNF checkType synTaut
