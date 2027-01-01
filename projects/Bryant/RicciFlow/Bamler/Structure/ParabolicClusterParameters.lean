/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.CommonSplittingParameters

/-! # Uniform constants for a close-in-time P-star pole cluster

Bamler III, `Cl_case_all_ti_close`. Actual membership in one unit P-star
ball gives common distance 2, retaining both costs in the triangle.
The separation and cardinality constants depend only on n,Y.
-/

set_option autoImplicit false
noncomputable section
open Set

namespace RicciFlow.Bamler.Structure

/-- A separation constant fixed before the tolerance, scale and poles. -/
def parabolicClusterSeparation (n : ℕ) (Y : ℝ) : ℝ :=
  max 100 (potentialSeparationDistanceThreshold n Y)

theorem parabolicClusterSeparation_spec (n : ℕ) (Y : ℝ) :
    100 ≤ parabolicClusterSeparation n Y ∧
      potentialSeparationDistanceThreshold n Y ≤ parabolicClusterSeparation n Y :=
  ⟨le_max_left _ _, le_max_right _ _⟩

/-- The time-cluster coefficient fits both the potential pole-gap bound
and the time windows of the small parabolic balls. -/
def parabolicClusterPoleGap (n : ℕ) (Y : ℝ) : ℝ :=
  min (potentialSeparationPoleGap n / (100 * parabolicClusterSeparation n Y) ^ 2)
    (1 / 1000)

theorem parabolicClusterPoleGap_pos (n : ℕ) (Y : ℝ) :
    0 < parabolicClusterPoleGap n Y := by
  have hD : 0 < parabolicClusterSeparation n Y :=
    lt_of_lt_of_le (by norm_num) (parabolicClusterSeparation_spec n Y).1
  exact lt_min (div_pos (potentialSeparationPoleGap_pos n) (by positivity)) (by norm_num)

/-- A power-law cardinality coefficient uniform over all k<=n. -/
def parabolicClusterCardinalityThreshold (n : ℕ) (Y : ℝ) : ℝ :=
  potentialCommonSplittingCardinalityThreshold n Y 2 *
    (100 * parabolicClusterSeparation n Y) ^ n

theorem parabolicClusterCardinalityThreshold_pos (n : ℕ) (Y : ℝ) :
    0 < parabolicClusterCardinalityThreshold n Y := by
  have hD : 0 < parabolicClusterSeparation n Y :=
    lt_of_lt_of_le (by norm_num) (parabolicClusterSeparation_spec n Y).1
  exact mul_pos (potentialCommonSplittingCardinalityThreshold_pos n Y 2) (by positivity)

/-- The selfsimilarity input for actual weak splitting of a pole cluster. -/
def parabolicClusterSelfsimilarThreshold (n : ℕ) (Y ε σ : ℝ) : ℝ :=
  potentialCommonSplittingSelfsimilarThreshold n Y 2 ε
    (σ / (100 * parabolicClusterSeparation n Y))

theorem parabolicClusterSelfsimilarThreshold_pos (n : ℕ) (Y : ℝ) {ε σ : ℝ}
    (hε : 0 < ε) (hσ : 0 < σ) :
    0 < parabolicClusterSelfsimilarThreshold n Y ε σ := by
  have hD : 0 < parabolicClusterSeparation n Y :=
    lt_of_lt_of_le (by norm_num) (parabolicClusterSeparation_spec n Y).1
  exact potentialCommonSplittingSelfsimilarThreshold_pos n Y 2 hε (by positivity)

end RicciFlow.Bamler.Structure
