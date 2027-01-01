/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.JonesBeta

/-!
# actual affine competitors for the Jones number

These statements use the existing extended-valued Jones number. The second
bound applies to arbitrary restrictions: measurability of the majorizing
constant suffices, so no measurability of the truncated ambient set is assumed.
-/

open Set Metric
open scoped ENNReal
noncomputable section
namespace MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Every genuine affine `k`-plane is a competitor for the existing Jones
number. No finiteness or integrability hypothesis is needed. -/
theorem Measure.jonesBetaSq_le_affine_competitor
    (μ : Measure E) (k : ℕ) (x : E) (r : ℝ) (Q : AffineSubspace ℝ E)
    [FiniteDimensional ℝ Q.direction] (hQ : (Q : Set E).Nonempty)
    (hQdim : Module.finrank ℝ Q.direction = k) :
    μ.jonesBetaSq k x r ≤ (ENNReal.ofReal r)⁻¹ ^ (k + 2) *
      ∫⁻ y in ball x r, ENNReal.ofReal (infDist y (Q : Set E) ^ 2) ∂μ := by
  unfold Measure.jonesBetaSq
  apply mul_le_mul_right
  exact iInf_le_of_le Q (iInf_le_of_le hQ
    (iInf_le_of_le (inferInstance : FiniteDimensional ℝ Q.direction)
      (iInf_le_of_le hQdim le_rfl)))

variable [OpensMeasurableSpace E]

/-- A uniform distance bound to a genuine affine competitor gives a beta
bound for an arbitrary restricted measure, with no measurable-set assumption. -/
theorem Measure.jonesBetaSq_restrict_le_of_infDist_le
    (μ : Measure E) (k : ℕ) (x : E) (r : ℝ) (Q : AffineSubspace ℝ E)
    [FiniteDimensional ℝ Q.direction] (hQ : (Q : Set E).Nonempty)
    (hQdim : Module.finrank ℝ Q.direction = k) {T : Set E} {a : ℝ}
    (hdist : ∀ y ∈ T ∩ ball x r, infDist y (Q : Set E) ≤ a) :
    (μ.restrict T).jonesBetaSq k x r ≤
      (ENNReal.ofReal r)⁻¹ ^ (k + 2) * ENNReal.ofReal (a ^ 2) *
        μ (T ∩ ball x r) := by
  apply ((μ.restrict T).jonesBetaSq_le_affine_competitor k x r Q hQ hQdim).trans
  rw [mul_assoc]
  apply mul_le_mul_right
  rw [Measure.restrict_restrict measurableSet_ball]
  calc
    (∫⁻ y in ball x r ∩ T, ENNReal.ofReal (infDist y (Q : Set E) ^ 2) ∂μ) ≤
        ∫⁻ _ in ball x r ∩ T, ENNReal.ofReal (a ^ 2) ∂μ := by
      apply setLIntegral_mono measurable_const
      intro y hy
      exact ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ infDist_nonneg (hdist y ⟨hy.2, hy.1⟩) 2)
    _ = ENNReal.ofReal (a ^ 2) * μ (T ∩ ball x r) := by
      rw [lintegral_const, Measure.restrict_apply_univ, inter_comm]

end MeasureTheory
