/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SelfsimilarPotentialComparison
import RicciFlow.Bamler.Structure.SelfsimilarPotentialVariation

/-! # Uniform parameters for the gradient-almost-constant lemma -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

namespace RicciFlow.Bamler.Structure

/-- The dimensionless total error obtained from gradient fluctuation,
potential comparison and potential-moment variation. -/
def gradientAlmostConstantBound (n : ℕ) (Y ε A δ : ℝ) : ℝ :=
  ε⁻¹ * (4 * Real.sqrt (2 * ε⁻¹) * Real.sqrt δ * Real.sqrt (ε⁻¹ * (1 + A)) +
    selfsimilarPotentialComparisonBound n Y ε A δ / 2 +
    ε⁻¹ * selfsimilarPotentialVariationBound n Y ε A δ / 2)

/-- The total factor tends to zero without any radius or time-interval parameter. -/
theorem tendsto_gradientAlmostConstantBound_zero (n : ℕ) (Y ε A : ℝ) :
    Tendsto (gradientAlmostConstantBound n Y ε A) (𝓝 0) (𝓝 0) := by
  unfold gradientAlmostConstantBound
  have h₁ : Tendsto
      (fun δ => 4 * Real.sqrt (2 * ε⁻¹) * Real.sqrt δ * Real.sqrt (ε⁻¹ * (1 + A)))
      (𝓝 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero, zero_mul] using
      (((Real.continuous_sqrt.tendsto 0).const_mul (4 * Real.sqrt (2 * ε⁻¹))).mul_const
        (Real.sqrt (ε⁻¹ * (1 + A))))
  have hsum := (h₁.add
    ((tendsto_selfsimilarPotentialComparisonBound_zero n Y ε A).div_const 2)).add
      (((tendsto_selfsimilarPotentialVariationBound_zero n Y ε A).const_mul ε⁻¹).div_const 2)
  simpa only [gradientAlmostConstantBound, zero_div, add_zero, mul_zero] using
    hsum.const_mul ε⁻¹

/-- A positive threshold is chosen before all geometric data. It controls
all positive selfsimilarity parameters up to and including the threshold. -/
theorem exists_gradientAlmostConstant_threshold
    (n : ℕ) (Y A : ℝ) {ε δstar : ℝ} (hε : 0 < ε) (hδstar : 0 < δstar) :
    ∃ δ₀ > 0, δ₀ ≤ ε / 2 ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀,
      gradientAlmostConstantBound n Y ε A δ ≤ δstar := by
  have he : ∀ᶠ δ in 𝓝 (0 : ℝ), gradientAlmostConstantBound n Y ε A δ < δstar :=
    (tendsto_gradientAlmostConstantBound_zero n Y ε A).eventually (gt_mem_nhds hδstar)
  obtain ⟨ρ, hρ, hbound⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨min (ε / 2) (ρ / 2), lt_min (half_pos hε) (half_pos hρ), min_le_left _ _, ?_⟩
  intro δ hδ
  apply (hbound ?_).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ.1.le]
  exact (hδ.2.trans (min_le_right _ _)).trans_lt (half_lt_self hρ)

end RicciFlow.Bamler.Structure
