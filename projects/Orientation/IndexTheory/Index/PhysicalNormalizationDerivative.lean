import IndexTheory.Index.PhysicalPhaseTransition
import IndexTheory.Index.OrbitPhaseKernelEquiv
import Mathlib.Tactic.Linter

/-! Differentiate the original physical phase normalization using its exact
fixed-slice and orbit identities. This keeps the original translated spinor
and avoids replacing the quotient transition by a linear model. -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.PhysicalNormalizationDerivative
open Set Topology Filter
open scoped ContDiff
open RegularPhaseSlice PhysicalPhaseTransition CirclePhaseSlice

variable {P E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- The derivative of the actual translated Circle orbit. -/
theorem hasDerivAt_shift (u : E) (x : P × E) :
    HasDerivAt (fun t : ℝ => UniversalCircle4.shiftCircle u (Circle.exp t) x)
      (orbitVector (x.1,u+x.2)) 0 := by
  convert (hasDerivAt_orbit (x.1,u+x.2)).sub_const (0,u) using 1
  simp [UniversalCircle4.shiftCircle]

/-- The normalization derivative kills the SAME original physical orbit tangent. -/
theorem derivative_orbit (u : E) (ℓ : E →L[ℂ] ℂ) {x : P × E}
    (hx : ℓ (u+x.2) ≠ 0) :
    fderiv ℝ (PhysicalPhaseTransition.normalize u ℓ) x
      (orbitVector (x.1,u+x.2)) = 0 := by
  have hc : UniversalCircle4.shiftCircle u (Circle.exp (0 : ℝ)) x = x := by
    simp [UniversalCircle4.shiftCircle]
  have hd := (normalize_contDiffAt u ℓ hx).differentiableAt (by simp)
  have hfd : HasFDerivAt (PhysicalPhaseTransition.normalize u ℓ)
      (fderiv ℝ (PhysicalPhaseTransition.normalize u ℓ) x)
      (UniversalCircle4.shiftCircle u (Circle.exp (0 : ℝ)) x) := hc.symm ▸ hd.hasFDerivAt
  have hcomp := hfd.comp_hasDerivAt 0 (hasDerivAt_shift u x)
  have he : (fun t : ℝ => PhysicalPhaseTransition.normalize u ℓ
      (UniversalCircle4.shiftCircle u (Circle.exp t) x)) =
      fun _ => PhysicalPhaseTransition.normalize u ℓ x := by
    funext t
    exact normalize_shift u ℓ (Circle.exp t) x
  change HasDerivAt (fun t : ℝ => PhysicalPhaseTransition.normalize u ℓ
    (UniversalCircle4.shiftCircle u (Circle.exp t) x)) _ _ at hcomp
  rw [he] at hcomp
  exact hcomp.unique (hasDerivAt_const 0 _)

/-- On a positive phase slice, the normalization derivative fixes every
actual tangent to its real phase hyperplane. -/
theorem derivative_phase (u : E) (ℓ : E →L[ℂ] ℂ) {x : P × E}
    (hx : u+x.2 ∈ sliceSet ℓ) (v : P × E) (hv : phaseFunctional ℓ v = 0) :
    fderiv ℝ (PhysicalPhaseTransition.normalize u ℓ) x v = v := by
  have hxne := sliceSet_subset_chartSet ℓ hx
  have hd := (normalize_contDiffAt u ℓ hxne).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
  have hfd : HasFDerivAt (PhysicalPhaseTransition.normalize u ℓ)
      (fderiv ℝ (PhysicalPhaseTransition.normalize u ℓ) x) (x + (0 : ℝ) • v) := by
    simpa using hd.hasFDerivAt
  have hcomp := hfd.comp_hasDerivAt 0 hline
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < (ℓ (u+(x+t • v).2)).re := by
    have hc : Continuous (fun t : ℝ => (ℓ (u+(x+t • v).2)).re) := by fun_prop
    exact hc.continuousAt.eventually_const_lt (by simpa using hx.2)
  have he : (fun t : ℝ => PhysicalPhaseTransition.normalize u ℓ (x+t • v)) =ᶠ[𝓝 0]
      (fun t : ℝ => x+t • v) := by
    filter_upwards [hpos] with t ht
    apply normalize_eq_self u ℓ
    refine ⟨?_,ht⟩
    change imaginaryFunctional ℓ (u+(x.2+t • v.2)) = 0
    rw [← add_assoc, map_add, map_smul]
    change (ℓ (u+x.2)).im + t * phaseFunctional ℓ v = 0
    rw [hx.1,hv,mul_zero,add_zero]
  exact (hcomp.congr_of_eventuallyEq he.symm).unique hline

/-- A linear map fixing the phase hyperplane and killing the original orbit
direction is the explicit phase projection. -/
theorem linear_eq_phaseProjection {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : X →L[ℝ] X) (L : X →L[ℝ] ℝ) (w : X) (hL : L w ≠ 0)
    (hphase : ∀ v, L v = 0 → D v = v) (horbit : D w = 0) :
    D = OrbitPhaseKernelEquiv.phaseProjection L w := by
  apply ContinuousLinearMap.ext
  intro v
  have hp := OrbitPhaseKernelEquiv.phaseProjection_phase L w v hL
  have hd : OrbitPhaseKernelEquiv.phaseProjection L w v + (L v / L w) • w = v := by
    rw [OrbitPhaseKernelEquiv.phaseProjection_apply]
    exact sub_add_cancel _ _
  calc
    D v = D (OrbitPhaseKernelEquiv.phaseProjection L w v + (L v / L w) • w) :=
      congrArg D hd.symm
    _ = OrbitPhaseKernelEquiv.phaseProjection L w v := by
      rw [map_add, map_smul, hphase _ hp, horbit, smul_zero, add_zero]

/-- On the actual positive slice, the derivative of the original nonlinear
normalization is exactly the projection cancelling its physical orbit vector. -/
theorem fderiv_normalize_on_slice (u : E) (ℓ : E →L[ℂ] ℂ) {x : P × E}
    (hx : u+x.2 ∈ sliceSet ℓ) :
    fderiv ℝ (PhysicalPhaseTransition.normalize u ℓ) x =
      OrbitPhaseKernelEquiv.phaseProjection (phaseFunctional ℓ)
        (orbitVector (x.1,u+x.2)) := by
  apply linear_eq_phaseProjection
  · rw [phaseFunctional_orbitVector]
    exact ne_of_gt hx.2
  · exact derivative_phase u ℓ hx
  · exact derivative_orbit u ℓ (sliceSet_subset_chartSet ℓ hx)

end IndexTheory.Index.PhysicalNormalizationDerivative
#lint- only unusedArguments simpNF checkType synTaut
