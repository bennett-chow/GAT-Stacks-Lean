/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ParabolicClusterParameters
import RicciFlow.Bamler.Structure.TwoPoleAlmostStaticParameters
import RicciFlow.Bamler.Structure.WeakSplittingDimensionBound

/-! # Uniform constants for the unit-scale preparation packing bound -/

set_option autoImplicit false
noncomputable section

namespace RicciFlow.Bamler.Structure

/-- The preparation packing coefficient, independent of the splitting
index, target tolerance, scale and pole count. -/
def parabolicPreparationCardinalityThreshold (n : ℕ) (Y : ℝ) : ℝ :=
  parabolicClusterCardinalityThreshold n Y * (1 + 3 / parabolicClusterPoleGap n Y)

theorem parabolicPreparationCardinalityThreshold_pos (n : ℕ) (Y : ℝ) :
    0 < parabolicPreparationCardinalityThreshold n Y := by
  have hβ := parabolicClusterPoleGap_pos n Y
  exact mul_pos (parabolicClusterCardinalityThreshold_pos n Y) (by positivity)

/-- One selfsimilarity threshold works for the final time cluster,
all earlier static clusters, and the excess-dimension obstruction. -/
def parabolicPreparationSelfsimilarThreshold (n : ℕ) (Y ε σ : ℝ) : ℝ :=
  let θ := min ε (weakSplittingDimensionThreshold n)
  let h := parabolicClusterPoleGap n Y * σ ^ 2
  min θ (min (parabolicClusterSelfsimilarThreshold n Y θ σ)
    (twoPoleAlmostStaticThreshold n Y 2 h θ))

theorem parabolicPreparationSelfsimilarThreshold_pos (n : ℕ) (Y : ℝ) {ε σ : ℝ}
    (hε : 0 < ε) (hσ : 0 < σ) :
    0 < parabolicPreparationSelfsimilarThreshold n Y ε σ := by
  have hθ : 0 < min ε (weakSplittingDimensionThreshold n) :=
    lt_min hε (weakSplittingDimensionThreshold_spec n).1
  exact lt_min hθ (lt_min (parabolicClusterSelfsimilarThreshold_pos n Y hθ hσ)
    (twoPoleAlmostStaticThreshold_pos n Y 2
      (mul_pos (parabolicClusterPoleGap_pos n Y) (sq_pos_of_pos hσ)) hθ))

end RicciFlow.Bamler.Structure
