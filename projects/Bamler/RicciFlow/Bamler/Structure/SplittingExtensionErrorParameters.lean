/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialParameters
import RicciFlow.Bamler.Structure.StrongSplittingGramWeighted
import RicciFlow.Bamler.Structure.CrossPoleTransferConstants

/-! # Uniform parameters for the five splitting-extension errors

The choices precede the flow, coordinates, scale and poles. The source
accuracy controls both target-band inclusion and all five normalized errors.
The geometric application takes theta=zeta*lambda².
-/

set_option autoImplicit false
noncomputable section
open Set
namespace RicciFlow.Bamler.Structure

/-- Source accuracy for all five errors, allowing the dimensional Gram sum. -/
def splittingExtensionSourceTolerance (n : ℕ) (Y A ε θ σ : ℝ) : ℝ :=
  let C := crossPoleTransferBound n (Y + 1) A ((A ^ 2 + 1)⁻¹) θ
  min (min ε (1 / 2)) (min ((A ^ 2 + 1)⁻¹) (σ / (C * ((n : ℝ) + 1) ^ 2)))

/-- Positive source accuracy, both time-inclusion caps, and one uniform
budget controlling every number of coordinates at most n. -/
theorem splittingExtensionSourceTolerance_spec (n : ℕ) (Y A θ : ℝ)
    {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) :
    let η := splittingExtensionSourceTolerance n Y A ε θ σ
    let C := crossPoleTransferBound n (Y + 1) A ((A ^ 2 + 1)⁻¹) θ
    η ∈ Ioc (0 : ℝ) (1 / 2) ∧ η ≤ ε ∧ η ≤ (A ^ 2 + 1)⁻¹ ∧
      C * ((n : ℝ) + 1) ^ 2 * η ≤ σ := by
  let C := crossPoleTransferBound n (Y + 1) A ((A ^ 2 + 1)⁻¹) θ
  have hC : 0 < C := crossPoleTransferBound_pos _ _ _ _ _
  have hA : 0 < A ^ 2 + 1 := by positivity
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hden : 0 < C * ((n : ℝ) + 1) ^ 2 := mul_pos hC (sq_pos_of_pos hn)
  dsimp only [splittingExtensionSourceTolerance]
  refine ⟨⟨lt_min (lt_min hε (by norm_num))
    (lt_min (inv_pos.mpr hA) (div_pos hσ hden)),
    (min_le_left _ _).trans (min_le_right _ _)⟩,
    (min_le_left _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ hden).mp ((min_le_right _ _).trans (min_le_right _ _))

/-- One dimension/entropy/transport/tolerance threshold for the five errors. -/
def splittingExtensionErrorThreshold (n : ℕ) (Y A ε θ σ : ℝ) : ℝ :=
  let η := splittingExtensionSourceTolerance n Y A ε θ σ
  min (crossPoleTransferThreshold n (Y + 1) A ((A ^ 2 + 1)⁻¹) θ)
    (min (almostRadialThreshold n Y η)
      (min (strongSplittingWeightedGramTolerance n η)
        (min (η / 2) (weakSplittingDimensionThreshold n))))

/-- The common positive threshold supplies both actual transfer producers
and the dimension bound, without dependence on the flow or coordinate count. -/
theorem splittingExtensionErrorThreshold_spec (n : ℕ) (Y A : ℝ)
    {ε θ σ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) (hσ : 0 < σ) :
    let η := splittingExtensionSourceTolerance n Y A ε θ σ
    let δ₀ := splittingExtensionErrorThreshold n Y A ε θ σ
    let tr := crossPoleTransferThreshold n (Y + 1) A ((A ^ 2 + 1)⁻¹) θ
    0 < δ₀ ∧ δ₀ ≤ min tr (almostRadialThreshold n Y η) ∧
      δ₀ ≤ min tr (min (strongSplittingWeightedGramTolerance n η) (η / 2)) ∧
      δ₀ ≤ weakSplittingDimensionThreshold n := by
  let η := splittingExtensionSourceTolerance n Y A ε θ σ
  have hη := (splittingExtensionSourceTolerance_spec n Y A θ hε hσ).1.1
  have hβ : 0 < (A ^ 2 + 1)⁻¹ := inv_pos.mpr (by positivity)
  have htr := (crossPoleTransferThreshold_pos_le n (Y + 1) A hβ hθ).1
  have hrad := (almostRadialThreshold_spec n Y hη).1
  have hgram := strongSplittingWeightedGramTolerance_pos n hη
  have hdim := (weakSplittingDimensionThreshold_spec n).1
  dsimp only [splittingExtensionErrorThreshold]
  refine ⟨lt_min htr (lt_min hrad (lt_min hgram (lt_min (half_pos hη) hdim))),
    le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)),
    le_min (min_le_left _ _) (le_min ?_ ?_), ?_⟩
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))

end RicciFlow.Bamler.Structure
