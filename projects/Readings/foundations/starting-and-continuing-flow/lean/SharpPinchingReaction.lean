/-
Copyright (c) 2026 Ricci Flow Stacks Project. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project
-/
import DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra.Pinching
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.FieldSimp

/-! # The sharp constant for the quartic pinching reaction

Hamilton's reaction polynomial has a greatest lower bound relative to the
product of the squared Ricci norm and its squared trace-free norm on the
positive, uniformly pinched three-dimensional Ricci cone.
-/

set_option autoImplicit false

namespace RicciFlow.SharpPinchingReaction

open DifferentialGeometry.Geometry.Curvature Set

/-- The reaction exponent supplied by a lower bound `Ric ≥ ε R g`. -/
noncomputable def reactionExponent (ε : ℝ) : ℝ :=
  6 * ε ^ 2 / ((1 - ε) ^ 2 + 2 * ε ^ 2)

private theorem denominator_pos (ε : ℝ) : 0 < (1 - ε) ^ 2 + 2 * ε ^ 2 := by
  by_cases h : ε = 0
  · simp [h]
  · positivity

/-- In the open range for a positive three-dimensional pinching cone, the
reaction exponent lies in the range of the favorable gradient-square terms. -/
theorem reactionExponent_mem_Ioo {ε : ℝ} (hε : 0 < ε) (hε3 : ε < 1 / 3) :
    reactionExponent ε ∈ Ioo 0 1 := by
  unfold reactionExponent
  refine ⟨div_pos (by positivity) (denominator_pos ε), (div_lt_one (denominator_pos ε)).mpr ?_⟩
  nlinarith only [mul_pos (by linarith : 0 < 1 + ε) (by linarith : 0 < 1 - 3 * ε)]
-- End of reactionExponent_mem_Ioo

private theorem gap_remainder (x y z : ℝ) :
    hamiltonCubicQ3 x y z - 3 * z ^ 2 * tracefreeRicciEigenNormSq3 x y z =
      2 * (x ^ 2 - z ^ 2) * (x - y) ^ 2 + 2 * (x ^ 2 - y ^ 2) * (x - y) * (y - z) := by
  unfold hamiltonCubicQ3 ricciEigenNormSq3 ricciEigenScalar3 ricciEigenTraceCube3
    tracefreeRicciEigenNormSq3 ricciEigenPairwiseGapSq3
  ring

private theorem fixed_minimum_bound {x y z : ℝ} (hxy : y ≤ x) (hyz : z ≤ y) (hz : 0 ≤ z) :
    6 * z ^ 2 * ricciEigenNormSq3 x y z * tracefreeRicciEigenNormSq3 x y z ≤
      ((x + y) ^ 2 + 2 * z ^ 2) * hamiltonCubicQ3 x y z := by
  let d := tracefreeRicciEigenNormSq3 x y z
  let w := (x + y) ^ 2 + 2 * z ^ 2
  have hd : 0 ≤ d := tracefreeRicciEigenNormSq3_nonneg x y z
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hxySq := pow_le_pow_left₀ (hz.trans hyz) hxy 2
  have hgap : 3 * d ≤ 2 * (x ^ 2 - z ^ 2) := by
    dsimp [d, tracefreeRicciEigenNormSq3, ricciEigenPairwiseGapSq3]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hyz),
      mul_nonneg hz (sub_nonneg.mpr (hyz.trans hxy))]
  have hq : 3 * d * (z ^ 2 + (x - y) ^ 2) ≤ hamiltonCubicQ3 x y z := by
    have hr := gap_remainder x y z
    change hamiltonCubicQ3 x y z - 3 * z ^ 2 * d = _ at hr
    nlinarith only [hr, mul_nonneg (mul_nonneg (sub_nonneg.mpr hxySq) (sub_nonneg.mpr hxy))
      (sub_nonneg.mpr hyz), mul_le_mul_of_nonneg_right hgap (sq_nonneg (x - y))]
  calc
    _ ≤ w * (3 * d * (z ^ 2 + (x - y) ^ 2)) := by
      change 6 * z ^ 2 * ricciEigenNormSq3 x y z * d ≤ _
      have hwz : 0 ≤ w - z ^ 2 := by dsimp [w]; nlinarith only [sq_nonneg (x + y), sq_nonneg z]
      have hprod := mul_nonneg (mul_nonneg hd hwz) (sq_nonneg (x - y))
      dsimp [w, ricciEigenNormSq3] at hprod ⊢
      nlinarith only [hprod]
    _ ≤ _ := mul_le_mul_of_nonneg_left hq hw

/-- The ordered Ricci eigenvalue cone supplies the sharp global lower bound
for Hamilton's quartic, including the case of vanishing trace-free part. -/
theorem sharp_quartic_bound {x y z ε : ℝ} (h : PinchEigen3 x y z ε)
    (hε : 0 < ε) (hR : 0 < ricciEigenScalar3 x y z) :
    reactionExponent ε * ricciEigenNormSq3 x y z * tracefreeRicciEigenNormSq3 x y z ≤
      hamiltonCubicQ3 x y z := by
  let w := (x + y) ^ 2 + 2 * z ^ 2
  let b := (1 - ε) ^ 2 + 2 * ε ^ 2
  let s := ricciEigenNormSq3 x y z
  let d := tracefreeRicciEigenNormSq3 x y z
  let q := hamiltonCubicQ3 x y z
  have hs : 0 ≤ s := ricciEigenNormSq3_nonneg x y z
  have hd : 0 ≤ d := tracefreeRicciEigenNormSq3_nonneg x y z
  have hz : 0 < z := (mul_pos hε hR).trans_le h.lower
  have hw : 0 < w := by dsimp [w]; positivity
  have hb : 0 < b := denominator_pos ε
  have hsl : ε * (x + y) ≤ z * (1 - ε) := by
    have hl := h.lower
    dsimp [ricciEigenScalar3] at hl
    linarith only [hl]
  have hsquare := pow_le_pow_left₀
    (mul_nonneg h.delta_nonneg (add_nonneg h.nonneg1 h.nonneg2)) hsl 2
  have hzcomp : ε ^ 2 * w ≤ b * z ^ 2 := by
    dsimp [w, b]
    nlinarith only [hsquare]
  have hbase : 6 * z ^ 2 * s * d ≤ w * q := fixed_minimum_bound h.ord12 h.ord23 h.nonneg3
  have hmul : w * (6 * ε ^ 2 * s * d) ≤ w * (b * q) := by
    nlinarith only [mul_le_mul_of_nonneg_left hbase hb.le,
      mul_le_mul_of_nonneg_right hzcomp (mul_nonneg hs hd)]
  have hscaled := le_of_mul_le_mul_left hmul hw
  change 6 * ε ^ 2 / b * s * d ≤ q
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hb]
  linarith only [hscaled]
-- End of sharp_quartic_bound

/-- The best constant for all spectra is attained at scalar one with the two
largest Ricci eigenvalues equal and the smallest eigenvalue exactly `ε`. -/
theorem isGreatest_reactionExponent {ε : ℝ} (hε : 0 < ε) (hε3 : ε < 1 / 3) :
    IsGreatest {α : ℝ | ∀ x y z : ℝ, PinchEigen3 x y z ε → 0 < ricciEigenScalar3 x y z →
      α * ricciEigenNormSq3 x y z * tracefreeRicciEigenNormSq3 x y z ≤ hamiltonCubicQ3 x y z}
      (reactionExponent ε) := by
  refine ⟨fun _ _ _ h hR => sharp_quartic_bound h hε hR, ?_⟩
  intro α hα
  let a := (1 - ε) / 2
  have haz : ε < a := by dsimp [a]; linarith
  have hsum : ricciEigenScalar3 a a ε = 1 := by dsimp [a, ricciEigenScalar3]; ring
  have hcone : PinchEigen3 a a ε ε :=
    ⟨le_rfl, haz.le, (hε.trans haz).le, (hε.trans haz).le, hε.le, hε.le, by simp [hsum]⟩
  have hnorm : 0 < ricciEigenNormSq3 a a ε := by unfold ricciEigenNormSq3; positivity
  have hd : 0 < tracefreeRicciEigenNormSq3 a a ε := by
    unfold tracefreeRicciEigenNormSq3 ricciEigenPairwiseGapSq3
    have hdiff := sq_pos_of_pos (sub_pos.mpr haz)
    linarith
  have heq : hamiltonCubicQ3 a a ε =
      reactionExponent ε * ricciEigenNormSq3 a a ε * tracefreeRicciEigenNormSq3 a a ε := by
    dsimp [reactionExponent, hamiltonCubicQ3, ricciEigenNormSq3, ricciEigenScalar3,
      ricciEigenTraceCube3, tracefreeRicciEigenNormSq3, ricciEigenPairwiseGapSq3, a]
    field_simp [(denominator_pos ε).ne']
    ring
  have hbound := hα a a ε hcone (by rw [hsum]; norm_num)
  rw [heq] at hbound
  exact le_of_mul_le_mul_right (le_of_mul_le_mul_right hbound hd) hnorm
-- End of isGreatest_reactionExponent

end RicciFlow.SharpPinchingReaction
