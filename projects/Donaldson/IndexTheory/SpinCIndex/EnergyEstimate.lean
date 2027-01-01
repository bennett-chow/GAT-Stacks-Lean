import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing the squared energy estimate with the first-order graph estimate

The existing Pro compact-error Fredholm producer uses a norm-sum estimate.
This elementary adapter derives it from the same coercivity used by the Air
energy resolvent, without adding a second geometric estimate as an input.
-/

noncomputable section

open scoped NNReal

namespace ContinuousLinearMap

variable {𝕜 V H F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Squared energy coercivity supplies the original first-order compact-error
estimate, with a genuine finite nonnegative constant. -/
theorem exists_norm_bound_of_energy_coercive (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2) :
    ∃ C : ℝ≥0, ∀ v, ‖v‖ ≤ C * (‖D v‖ + ‖i v‖) := by
  obtain ⟨c, hc, hb⟩ := h
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  refine ⟨⟨(Real.sqrt c)⁻¹, inv_nonneg.mpr hs.le⟩, fun v => ?_⟩
  have he : Real.sqrt c * ‖v‖ ≤ ‖D v‖ + ‖i v‖ := by
    apply (sq_le_sq₀ (mul_nonneg hs.le (norm_nonneg _))
      (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hc.le]
    nlinarith [hb v, mul_nonneg (norm_nonneg (i v)) (norm_nonneg (D v))]
  change ‖v‖ ≤ (Real.sqrt c)⁻¹ * (‖D v‖ + ‖i v‖)
  calc
    _ = (Real.sqrt c)⁻¹ * (Real.sqrt c * ‖v‖) := by rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hs.le)

end ContinuousLinearMap
