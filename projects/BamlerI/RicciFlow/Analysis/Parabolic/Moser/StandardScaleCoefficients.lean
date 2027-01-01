/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Moser.NormalizedCylinderGain

/-! # Exact coefficients on the original parabolic scale -/
namespace RicciFlow.Analysis.Parabolic

/-- With outer radius three halves of r, inner radius r, original time length
four r squared and inner bottom one r squared below the top, the normalized
energy coefficient loses every radius and time factor exactly. -/
theorem standard_scale_energy_coefficient
    {r C L V W b d : ℝ} (hr : 0 < r) :
    r ^ 2 * ((V * L) *
      (2 * (64 * C / (3 * r / 2 - r) ^ 2 + 4 * d / ((b - r ^ 2) - (b - 4 * r ^ 2)))) * W) =
      (V * L) * (2 * (256 * C + 4 * d / 3)) * W := by
  rw [show 3 * r / 2 - r = r / 2 by ring,
    show (b - r ^ 2) - (b - 4 * r ^ 2) = 3 * r ^ 2 by ring]
  field_simp [hr.ne']
  ring

/-- The original actual ball-volume normalization exactly cancels the
Sobolev radius and volume powers. The lower-order Sobolev term r to minus two
and the original four r squared time interval contribute precisely nine halves. -/
theorem standard_scale_sobolev_coefficient
    {r V S ν b : ℝ} (hr : 0 < r) (hV : 0 < V) :
    ((S * r ^ 2 / V ^ (2 / ν)) * (1 / 2 + (r ^ 2)⁻¹ * (b - (b - 4 * r ^ 2)))) *
      (r ^ 2 * V) ^ ((1 + 2 / ν) - 1) / (r ^ 2) ^ (1 + 2 / ν) = (9 / 2 : ℝ) * S := by
  have hlow : (1 / 2 : ℝ) + (r ^ 2)⁻¹ * (b - (b - 4 * r ^ 2)) = 9 / 2 := by
    field_simp
    ring
  rw [hlow, show (1 + 2 / ν) - 1 = 2 / ν by ring]
  have h := sobolev_parabolic_scale_cancellation (C := (9 / 2 : ℝ) * S)
    (α := 2 / ν) (sq_pos_of_pos hr) hV
  convert h using 1
  ring

end RicciFlow.Analysis.Parabolic
