/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SplittingExtensionScaleParameters
import RicciFlow.Bamler.Structure.SplittingExtensionErrorParameters
import RicciFlow.Bamler.Structure.SplittingExtensionMeanParameters

/-! # A uniform threshold for both primary splitting-extension error producers -/

set_option autoImplicit false
noncomputable section
open Set
namespace RicciFlow.Bamler.Structure

/-- One threshold for the analytic and positive-mean errors, chosen before any
flow, poles, coordinates or radius. The cutoff is reduced internally. -/
def splittingExtensionThreshold (n : ℕ) (Y A ε ℓ β ζ : ℝ) : ℝ :=
  let η := splittingExtensionWeakTolerance ε
  let ζ₀ := min (min ζ (1 / 2)) (η * β ^ 2)
  let σ := splittingExtensionAnalyticErrorTolerance n η β ℓ
  min (splittingExtensionErrorThreshold n Y A ε (ζ₀ * ℓ ^ 2) σ)
    (splittingExtensionErrorThreshold n Y A ε (ζ₀ * ℓ ^ 2)
      (splittingExtensionMeanErrorTolerance n ℓ ζ₀))

/-- The reduced cutoff is admissible and the common threshold is positive and
below both actual error thresholds, with no monotonicity assumption. -/
theorem splittingExtensionThreshold_spec (n : ℕ) (Y A : ℝ) {ε ℓ β ζ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hβ : 0 < β) (hζ : 0 < ζ) :
    let η := splittingExtensionWeakTolerance ε
    let ζ₀ := min (min ζ (1 / 2)) (η * β ^ 2)
    let σ := splittingExtensionAnalyticErrorTolerance n η β ℓ
    let δ₀ := splittingExtensionThreshold n Y A ε ℓ β ζ
    ζ₀ ∈ Ioo (0 : ℝ) 1 ∧ ζ₀ ≤ ζ ∧ ζ₀ ≤ η * β ^ 2 ∧
      0 < δ₀ ∧
      δ₀ ≤ splittingExtensionErrorThreshold n Y A ε (ζ₀ * ℓ ^ 2) σ ∧
      δ₀ ≤ splittingExtensionErrorThreshold n Y A ε (ζ₀ * ℓ ^ 2)
        (splittingExtensionMeanErrorTolerance n ℓ ζ₀) := by
  let η := splittingExtensionWeakTolerance ε
  let ζ₀ := min (min ζ (1 / 2)) (η * β ^ 2)
  let σ := splittingExtensionAnalyticErrorTolerance n η β ℓ
  have hη := (splittingExtensionWeakTolerance_spec hε).1.1
  have hζ₀ : ζ₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (lt_min hζ (by norm_num)) (mul_pos hη (sq_pos_of_pos hβ)),
      ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by norm_num)⟩
  have hθ : 0 < ζ₀ * ℓ ^ 2 := mul_pos hζ₀.1 (sq_pos_of_pos hℓ)
  have hσ : 0 < σ := (splittingExtensionAnalyticErrorTolerance_spec n hη hβ hℓ).1
  have hm := (splittingExtensionMeanErrorTolerance_spec n hℓ hζ₀.1).1
  exact ⟨hζ₀, (min_le_left _ _).trans (min_le_left _ _), min_le_right _ _,
    lt_min (splittingExtensionErrorThreshold_spec n Y A hε hθ hσ).1
      (splittingExtensionErrorThreshold_spec n Y A hε hθ hm).1,
    min_le_left _ _, min_le_right _ _⟩

end RicciFlow.Bamler.Structure
