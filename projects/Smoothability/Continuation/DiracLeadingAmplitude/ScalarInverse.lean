import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Basic.Real.Basic

/-! Real rescaling of a continuous linear map and its canonical inverse. -/

noncomputable section

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [Semiring 𝕜] [Algebra ℝ 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousConstSMul ℝ E] [IsScalarTower ℝ 𝕜 E]
  [AddCommMonoid F] [Module 𝕜 F] [Module ℝ F] [TopologicalSpace F]
  [ContinuousConstSMul ℝ F] [IsScalarTower ℝ 𝕜 F]

private theorem real_smul_inverse_identities {L : E →L[𝕜] F}
    (hL : L.IsInvertible) {r : ℝ} (hr : r ≠ 0) :
    (r • L).comp (r⁻¹ • L.inverse) = .id 𝕜 F ∧
      (r⁻¹ • L.inverse).comp (r • L) = .id 𝕜 E := by
  constructor
  · ext y
    change r • L (r⁻¹ • L.inverse y) = y
    rw [map_smul_of_tower, hL.self_apply_inverse, smul_smul, mul_inv_cancel₀ hr,
      one_smul]
  · ext x
    change r⁻¹ • L.inverse (r • L x) = x
    rw [map_smul_of_tower, hL.inverse_apply_self, smul_smul, inv_mul_cancel₀ hr,
      one_smul]

/-- Multiplication by a nonzero real scalar preserves invertibility of the original map. -/
theorem IsInvertible.real_smul {L : E →L[𝕜] F} (hL : L.IsInvertible)
    {r : ℝ} (hr : r ≠ 0) : (r • L).IsInvertible := by
  obtain ⟨hleft, hright⟩ := real_smul_inverse_identities hL hr
  exact IsInvertible.of_inverse hleft hright

/-- The canonical inverse of a real multiple is the inverse real multiple of the canonical
inverse. This includes zero scalars and noninvertible maps. -/
@[simp]
theorem inverse_real_smul (r : ℝ) (L : E →L[𝕜] F) :
    (r • L).inverse = r⁻¹ • L.inverse := by
  classical
  by_cases hr : r = 0
  · subst r
    have hz : (0 : ℝ) • L = 0 := by
      ext x
      exact zero_smul ℝ (L x)
    rw [hz, inverse_zero, inv_zero]
    ext x
    change (0 : E) = (0 : ℝ) • L.inverse x
    exact (zero_smul ℝ (L.inverse x)).symm
  by_cases hL : L.IsInvertible
  · obtain ⟨hleft, hright⟩ := real_smul_inverse_identities hL hr
    exact inverse_eq hleft hright
  · have hscaled : ¬ (r • L).IsInvertible := by
      intro h
      apply hL
      have hh := h.real_smul (inv_ne_zero hr)
      simpa only [smul_smul, inv_mul_cancel₀ hr, one_smul] using hh
    rw [inverse_of_not_isInvertible hscaled, inverse_of_not_isInvertible hL]
    ext x
    change (0 : E) = r⁻¹ • (0 : E)
    exact (smul_zero r⁻¹).symm

end ContinuousLinearMap
