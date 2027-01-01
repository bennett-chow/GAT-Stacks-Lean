/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.RadialDilation
import HarmonicMaps.QuantitativeStratification.Symmetry

/-!
# Oscillation transfer from the actual symmetry score

The H1 radial-dilation estimate transfers inner-ball oscillation to the full
source ball B2 using the assigned-plane score of the same Sobolev witness.
This estimate is independent of an epsilon-regularity theorem.
-/
open MeasureTheory Set Metric
open scoped ENNReal NNReal Topology
noncomputable section
namespace DeGiorgi
variable {d n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ (Fin n)

/-- The radius-transfer estimate uses the actual assigned-plane score at radius2,
without replacing the function or its Sobolev witness. -/
theorem average_oscillation_ball_two_le_inner_add_symmetry
    {u : E → F} (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) (ball (0 : E) 2))
    (P : Submodule ℝ E) (c : F) :
    (⨍ x in ball (0 : E) 2, ‖u x - ⨍ y in ball (0 : E) 2, u y‖ ^ 2) ≤
      2 * (⨍ x in ball (0 : E) 1, ‖u x - c‖ ^ 2) +
        4 * (2 : ℝ) ^ d * weakSymmetryEnergy hu P 0 2 := by
  have h := average_oscillation_ball_two_le_inner_add_radial hu c
  have hrad := radial_average_le_two_mul_weakSymmetryEnergy hu P (0 : E) (Subset.rfl)
  simp only [sub_zero] at hrad
  have hm := mul_le_mul_of_nonneg_left hrad
    (show 0 ≤ 2 * (2 : ℝ) ^ d by positivity)
  linarith only [h, hm]

end DeGiorgi
end
