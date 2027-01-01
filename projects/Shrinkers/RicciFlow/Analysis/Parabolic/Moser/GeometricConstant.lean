/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.LocalGeometry.StandardScale
import RicciFlow.Analysis.Parabolic.Moser.MeanValueConstantPositive

/-! # Mean-value constants depend only on dimensionless geometric bounds -/
noncomputable section
namespace RicciFlow.Analysis.Parabolic
open RicciFlow.Analysis.Sobolev

/-- The complete geometric mean-value constant depends only on n, Lambda,
kappa H, Theta H and QH. -/
def geometricMeanValueConstant (n : ℕ) (Λ kH θH QH : ℝ) : ℝ :=
  standardMeanValueConstant (localSobolevDimension n) n Λ θH QH
    (uniformLocalSobolevCoefficient n kH) 1

theorem geometricMeanValueConstant_pos (n : ℕ) {Λ : ℝ} (hΛ : 0 < Λ)
    (kH θH QH : ℝ) : 0 < geometricMeanValueConstant n Λ kH θH QH :=
  standardMeanValueConstant_pos _ _ hΛ _ _ _ _

/-- The dimensionless constant is exactly the coefficient produced by the
checked Moser iteration at any horizon. -/
theorem geometricMeanValueConstant_eq (n : ℕ) (Λ κ θ Q H₀ : ℝ) :
    geometricMeanValueConstant n Λ (κ * H₀) (θ * H₀) (Q * H₀) =
      standardMeanValueConstant (localSobolevDimension n) n Λ θ Q
        (uniformLocalSobolevCoefficient n (κ * H₀)) H₀ := by
  unfold geometricMeanValueConstant standardMeanValueConstant
  rw [show 4 * (Q * H₀ + θ * H₀) * 1 = 4 * (Q + θ) * H₀ by ring]

end RicciFlow.Analysis.Parabolic
