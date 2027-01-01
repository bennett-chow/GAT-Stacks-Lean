/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra.Pinching

/-! # The reaction term in the improved Ricci pinching estimate

Hamilton's quotient uses the difference between its quartic reaction polynomial
and a multiple of the product of the squared Ricci and trace-free Ricci norms.
-/

namespace DifferentialGeometry.Geometry.Curvature

/-- For ordered nonnegative Ricci eigenvalues, the quartic is at least three
times the square of the smallest eigenvalue times the trace-free squared norm. -/
theorem three_mul_min_sq_mul_tracefree_le_hamiltonCubicQ3
    {x y z : ℝ} (hxy : y ≤ x) (hyz : z ≤ y) (hz : 0 ≤ z) :
    3 * z ^ 2 * tracefreeRicciEigenNormSq3 x y z ≤ hamiltonCubicQ3 x y z := by
  let a := x - y
  let b := y - z
  have ha : 0 ≤ a := sub_nonneg.mpr hxy
  have hb : 0 ≤ b := sub_nonneg.mpr hyz
  have hx : z + b + a = x := by
    dsimp [a, b]
    ring
  have hy : z + b = y := by
    dsimp [b]
    ring
  have hq := hamiltonCubicQ3_ordered_gaps a b z
  have hd := ricciEigenPairwiseGapSq3_ordered_gaps a b z
  rw [hx, hy] at hq hd
  rw [hq, tracefreeRicciEigenNormSq3, hd]
  calc
    _ = z ^ 2 * orderedEigenPairwiseGapSq3 a b := by ring
    _ ≤ _ := hamiltonCubicQOrderedGaps3_ge_zSq_pairwise a b z ha hb hz

/-- The algebraic reaction in the quotient has the required sign for every
exponent at most three times the square of the preserved Ricci pinching constant. -/
theorem PinchEigen3.reaction_nonpos_of_exponent_le_three_mul_sq
    {x y z ε δ : ℝ} (h : PinchEigen3 x y z ε) (hδ : δ ≤ 3 * ε ^ 2) :
    δ * ricciEigenNormSq3 x y z * tracefreeRicciEigenNormSq3 x y z -
      hamiltonCubicQ3 x y z ≤ 0 := by
  have hnorm := ricciEigenNormSq3_nonneg x y z
  have hdef := tracefreeRicciEigenNormSq3_nonneg x y z
  have hsquare : (ε * ricciEigenScalar3 x y z) ^ 2 ≤ z ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg h.delta_nonneg h.scalar_nonneg) h.lower 2
  have hsmall : ε ^ 2 * ricciEigenNormSq3 x y z ≤ z ^ 2 := by
    calc
      _ ≤ ε ^ 2 * ricciEigenScalar3 x y z ^ 2 :=
        mul_le_mul_of_nonneg_left h.norm_le_scalar_sq (sq_nonneg ε)
      _ = (ε * ricciEigenScalar3 x y z) ^ 2 := by ring
      _ ≤ _ := hsquare
  apply sub_nonpos.mpr
  calc
    _ ≤ 3 * ε ^ 2 * ricciEigenNormSq3 x y z * tracefreeRicciEigenNormSq3 x y z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ hnorm) hdef
    _ ≤ 3 * z ^ 2 * tracefreeRicciEigenNormSq3 x y z := by
      apply mul_le_mul_of_nonneg_right _ hdef
      linarith only [hsmall]
    _ ≤ _ := three_mul_min_sq_mul_tracefree_le_hamiltonCubicQ3 h.ord12 h.ord23 h.nonneg3

end DifferentialGeometry.Geometry.Curvature
