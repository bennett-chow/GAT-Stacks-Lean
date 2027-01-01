import IndexTheory.Index.PhysicalNormalizationDerivative
import Mathlib.Tactic.Linter

/-! The derivative of actual physical normalization at every nonzero phase
point: first rotate to its genuine positive representative, then remove the
original orbit tangent by the actual phase projection. -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.PhysicalNormalizationTransport
open Set Topology
open scoped ContDiff
open RegularPhaseSlice CirclePhaseSlice PhysicalPhaseTransition
open PhysicalNormalizationDerivative

variable {P E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

def spinorRotation (z : Circle) : E ≃L[ℂ] E where
  toLinearEquiv := LinearEquiv.smulOfNeZero ℂ E (z : ℂ) z.coe_ne_zero
  continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

def rotation (z : Circle) : (P × E) ≃L[ℝ] (P × E) :=
  (ContinuousLinearEquiv.refl ℝ P).prodCongr ((spinorRotation (E := E) z).restrictScalars ℝ)

theorem rotation_apply (z : Circle) (v : P × E) :
    rotation z v = (v.1, (z : ℂ) • v.2) := rfl

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem shifted_physical (u : E) (z : Circle) (x : P × E) :
    u+(UniversalCircle4.shiftCircle u z x).2 = (z : ℂ) • (u+x.2) := by
  change u+((z : ℂ) • (u+x.2)-u) = _
  abel

theorem hasFDerivAt_shift (u : E) (z : Circle) (x : P × E) :
    HasFDerivAt (UniversalCircle4.shiftCircle u z) (rotation (P := P) z).toContinuousLinearMap x := by
  convert (rotation (P := P) (E := E) z).hasFDerivAt.add_const
    (0,(z : ℂ) • u-u) using 1
  funext y
  apply Prod.ext
  · simp [UniversalCircle4.shiftCircle, rotation_apply]
  · change (z : ℂ) • (u+y.2)-u = (z : ℂ) • y.2 + ((z : ℂ) • u-u)
    rw [smul_add]
    abel

/-- Differentiate the whole-function identity expressing orbit invariance. -/
theorem fderiv_shift (u : E) (ℓ : E →L[ℂ] ℂ) (z : Circle) {x : P × E}
    (hx : ℓ (u+x.2) ≠ 0) :
    fderiv ℝ (PhysicalPhaseTransition.normalize u ℓ) x =
      (fderiv ℝ (PhysicalPhaseTransition.normalize u ℓ)
        (UniversalCircle4.shiftCircle u z x)).comp (rotation (P := P) z).toContinuousLinearMap := by
  have hy : ℓ (u+(UniversalCircle4.shiftCircle u z x).2) ≠ 0 := by
    rw [shifted_physical, map_smul]
    exact mul_ne_zero z.coe_ne_zero hx
  have hd := ((normalize_contDiffAt u ℓ hy).differentiableAt (by simp)).hasFDerivAt.comp x
    (hasFDerivAt_shift u z x)
  have heq : (PhysicalPhaseTransition.normalize (P := P) u ℓ) ∘ UniversalCircle4.shiftCircle u z =
      PhysicalPhaseTransition.normalize u ℓ := by
    funext y
    exact normalize_shift u ℓ z y
  rw [heq] at hd
  exact hd.fderiv

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem normalized_positive (u : E) (ℓ : E →L[ℂ] ℂ) {x : P × E}
    (hx : ℓ (u+x.2) ≠ 0) :
    u+(PhysicalPhaseTransition.normalize u ℓ x).2 ∈ sliceSet ℓ := by
  change u+(normalizeScalar ℓ (u+x.2)-u) ∈ _
  have he : u+(normalizeScalar ℓ (u+x.2)-u) = normalizeScalar ℓ (u+x.2) := by abel
  rw [he]
  exact normalizeScalar_mem_sliceSet ℓ hx

/-- Exact derivative on the full original nonzero-phase domain. -/
theorem fderiv_normalize (u : E) (ℓ : E →L[ℂ] ℂ) {x : P × E}
    (hx : ℓ (u+x.2) ≠ 0) :
    fderiv ℝ (PhysicalPhaseTransition.normalize u ℓ) x =
      (OrbitPhaseKernelEquiv.phaseProjection (phaseFunctional ℓ)
        (orbitVector ((PhysicalPhaseTransition.normalize u ℓ x).1,
          u+(PhysicalPhaseTransition.normalize u ℓ x).2))).comp
            (rotation (P := P) (phase ⟨ℓ (u+x.2),hx⟩)⁻¹).toContinuousLinearMap := by
  rw [fderiv_shift u ℓ (phase ⟨ℓ (u+x.2),hx⟩)⁻¹ hx,
    ← normalize_eq_shift u ℓ hx,
    fderiv_normalize_on_slice u ℓ (normalized_positive u ℓ hx)]

end IndexTheory.Index.PhysicalNormalizationTransport
#lint- only unusedArguments simpNF checkType synTaut
