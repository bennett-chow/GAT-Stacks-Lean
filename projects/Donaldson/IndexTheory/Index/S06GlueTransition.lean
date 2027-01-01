import IndexTheory.Index.ActualContinuousQuotientOrientationConsumer
import Mathlib.Tactic.Linter

/-!
# S06 glue, step A: the transition consumer over an open invariant part of the fibre

This is Codex's `ActualContinuousQuotientOrientationConsumer.actual_continuous_quotient_derivative_oriented`
(baseline `2026-10-20-135843`) with one change: the continuous kernel-orientation field lives over
`O ∩ equationFiber f g η` for an open set `O` whose fibre part is circle-invariant, instead of over
the whole fibre. This is the base of Air's package in `S06FieldInterface.KernelOrientationNear`.

The extra premise is that the parametrized point `x = parametrization A.chart ((0,0),η) v` lies
in `O`. Its normalization `y` then lies in `O ∩ equationFiber` by invariance, and circle
equivariance of the field comes from Codex's
`ContinuousPhysicalKernelOrientation.normalized_preserves_orientation`, which is stated for any
invariant base set. The proof is otherwise Codex's.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.S06GlueTransition
open Set Topology Bundle
open GivenKernelOrientationSection ContinuousPhysicalKernelOrientation
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology
open scoped ContDiff
open RegularFiberQuotientPatch RegularFiberQuotientCompatibility PositivePhaseChartData
open SplitSubmersionLevelSet UniversalPhaseSlice4 RegularPhaseSlice CirclePhaseSlice
open PhaseEquationKernelOrder PhaseFiberTangentCoordinates PhaseFiberKernelTransport
open PhysicalNormalizationTransport PhysicalEquivariantDerivative

variable {P E F Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

omit [CompleteSpace P] [CompleteSpace E] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [CompleteSpace F] in
/-- **Step A.** Orientation of the actual quotient transition derivative from a continuous
kernel-orientation field over `O ∩ equationFiber f g η`, for an open set `O` whose fibre part is
circle-invariant, at every overlap point whose representative lies in `O`. -/
theorem transition_oriented_near {V κ : Type*}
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
    (O : Set (P × E))
    (hO : ∀ (z : Circle) x, x ∈ O ∩ equationFiber f g η →
      UniversalCircle4.shiftCircle u z x ∈ O)
    (ZK : VectorBundleCore ℝ ↥(O ∩ equationFiber f g η) V κ)
    (eK : ∀ x : ↥(O ∩ equationFiber f g η), V ≃L[ℝ] (fderiv ℝ (joined f g η) x.val).ker)
    (HK : ZK.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal
      (fun x : ↥(O ∩ equationFiber f g η) => fderiv ℝ (joined f g η) x.val))
    (hbase : ∀ z, (HK z).val.1 = z.1)
    (he : ∀ x w, (HK ⟨x,w⟩).val.2 = (eK x w : P × E))
    {n : ℕ} (hdim : Module.finrank ℝ V = n)
    (oK : ∀ x : ↥(O ∩ equationFiber f g η),
      Orientation ℝ (fderiv ℝ (joined f g η) x.val).ker (Fin n))
    (hoK : Continuous (sectionRay
      (fun x : ↥(O ∩ equationFiber f g η) => fderiv ℝ (joined f g η) x.val) ZK eK hdim oK))
    {v : (derivative f g u ψ₁ a₁).ker} (hvq : v ∈ (eA.symm.trans eB).source)
    (hxO : parametrization A.chart ((0,0),η) v ∈ O) :
    let hv : v ∈ PhaseFiberTransition.overlap u (innerSL ℂ ψ₂) A.chart B.chart η :=
      (exact_overlap A B η hS act ha eA eB hA hB) ▸ hvq
    let x := parametrization A.chart ((0,0),η) v
    let y := PhysicalPhaseTransition.normalize u (innerSL ℂ ψ₂) x
    let H := joined f g η
    let hd := (joined_contDiff f g hf hg η).differentiable (by simp)
    let hx : H x = 0 := joined_zero f g u (innerSL ℂ ψ₁) (innerSL ℂ ψ₂) A.chart B.chart A.chart_eq η hv
    let hℓ : 0 < ((innerSL ℂ ψ₁) (u+x.2)).re := A.source_positive (A.chart.map_target hv.1)
    let hm : (innerSL ℂ ψ₂) (u+x.2) ≠ 0 := hv.2.1
    let hK : ∀ (z : Circle) x, x ∈ O ∩ equationFiber f g η →
        UniversalCircle4.shiftCircle u z x ∈ O ∩ equationFiber f g η :=
      fun z x hx => ⟨hO z x hx, (hS z x).mpr hx.2⟩
    let xK : ↥(O ∩ equationFiber f g η) := ⟨x, hxO, by
      have hh : (f x,g x-η) = (0,0) := hx
      exact ⟨congrArg Prod.fst hh,sub_eq_zero.mp (congrArg Prod.snd hh)⟩⟩
    let yK := normalizedBase u (O ∩ equationFiber f g η) hK (innerSL ℂ ψ₂) xK hm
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
      let c₂ := targetCoordinates f g hf hg u (innerSL ℂ ψ₁) (innerSL ℂ ψ₂) A.chart B.chart
        A.chart_eq B.chart_eq B.inverse_smooth η hS hv
      ∃ T : (derivative f g u ψ₁ a₁).ker ≃L[ℝ] (derivative f g u ψ₂ a₂).ker,
        fderiv ℝ (eA.symm.trans eB) v = T.toContinuousLinearMap ∧
        Orientation.map ιK T.toLinearEquiv
          (Orientation.map ιK c₁.symm.toLinearEquiv ox) =
            Orientation.map ιK c₂.symm.toLinearEquiv oy := by
  intro hv x y H hd hx hℓ hm hK xK yK ιK _ _ b b' σ o o' wx wy hwx hy hwy hl hm' ox oy c₁ c₂
  have ho := normalized_preserves_orientation H hd u U heq
    (O ∩ equationFiber f g η) hK ZK eK HK hbase he hdim oK hoK
    (innerSL ℂ ψ₂) xK hm
  exact ActualQuotientOrientationConsumer.actual_quotient_derivative_oriented
    hf hg A B η hS act ha eA eB hA hB U heq hvq b b' σ o o' ho

end IndexTheory.Index.S06GlueTransition

#lint- only unusedArguments simpNF checkType synTaut
