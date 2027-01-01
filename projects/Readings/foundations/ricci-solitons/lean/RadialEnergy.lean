/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Radial curvature energies on a Kähler surface

This is the one-variable part of the calculation. In the course coordinates
the profile is H(v), its derivative is p(v), and the three sectional entries
are A, B and C. The curvature matrix and the sphere volume factor are
geometric inputs to the interpretation of the integral.
-/

noncomputable section

namespace RicciFlow.Geometry.RadialEnergy

/-- Rows and columns are ordered by the pairs 01, 23, 02, 13, 03, 12. -/
def blocks (A B C : ℝ) : Fin 6 → Fin 6 → ℝ :=
  ![![A, 2 * C, 0, 0, 0, 0], ![2 * C, B, 0, 0, 0, 0],
    ![0, 0, C, C, 0, 0], ![0, 0, C, C, 0, 0],
    ![0, 0, 0, 0, C, -C], ![0, 0, 0, 0, -C, C]]

/-- Count both orders within each skew pair in the full tensor convention. -/
theorem block_contractions (A B C : ℝ) :
    2 * (∑ i, blocks A B C i i) = 2 * (A + B + 4 * C) ∧
    4 * (∑ i, ∑ j, (blocks A B C i j) ^ 2) = 4 * (A ^ 2 + B ^ 2 + 16 * C ^ 2) := by
  simp [Fin.sum_univ_succ, blocks]
  constructor <;> ring

/-- The quadratic form is positive on unit simple bivectors. The first hypothesis
on the coordinates is the Plücker relation, in the order used for the blocks. -/
theorem sectional_pos {A B C x y r s u w : ℝ}
    (hA : 0 < A) (hC : 0 < C) (hdet : 4 * C ^ 2 < A * B)
    (hs : x * y - r * s + u * w = 0)
    (hn : x ^ 2 + y ^ 2 + r ^ 2 + s ^ 2 + u ^ 2 + w ^ 2 = 1) :
    0 < A * x ^ 2 + 4 * C * x * y + B * y ^ 2 +
      C * ((r + s) ^ 2 + (u - w) ^ 2) := by
  have hD : 0 < A * B - 4 * C ^ 2 := sub_pos.mpr hdet
  have he : 0 ≤ C * ((r + s) ^ 2 + (u - w) ^ 2) :=
    mul_nonneg hC.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  by_cases hy : y = 0
  · subst y
    have ht : x ^ 2 + (r + s) ^ 2 + (u - w) ^ 2 = 1 := by
      linear_combination hn - 2 * hs
    rcases eq_or_ne x 0 with hx | hx
    · subst x
      linarith [congrArg (fun t : ℝ => C * t) ht]
    · have h := mul_pos hA (sq_pos_of_ne_zero hx)
      linarith
  · apply pos_of_mul_pos_right _ hA.le
    nlinarith only [mul_nonneg hA.le he, sq_nonneg (A * x + 2 * C * y),
      mul_pos hD (sq_pos_of_ne_zero hy)]

/-- Difference of the squared tensor norm and squared scalar curvature
for the three curvature blocks in the book, in the full tensor convention. -/
def gap (A B C : ℝ) : ℝ :=
  4 * (A ^ 2 + B ^ 2 + 16 * C ^ 2) - (2 * (A + B + 4 * C)) ^ 2

/-- Boundary value in terms of the profile derivative and the ratio H(v)/v. -/
def boundary (p z : ℝ) : ℝ := (p - 1 / 2) ^ 2 + 2 * (z - 1 / 2) ^ 2

/-- The primitive absorbs the weight v in the radial volume element. -/
theorem hasDerivAt_boundary {H p : ℝ → ℝ} {v t : ℝ}
    (hv : v ≠ 0) (hH : HasDerivAt H (p v) v) (hp : HasDerivAt p t v) :
    HasDerivAt (fun w => -2 * boundary (p w) (H w / w))
      (v * gap (-t / 2) ((1 / 2 - H v / v) / v)
        ((H v / v - p v) / (4 * v))) v := by
  have hz := hH.div (hasDerivAt_id' v) hv
  have hd := (((hp.sub_const (1 / 2 : ℝ)).pow 2).add
    (((hz.sub_const (1 / 2 : ℝ)).pow 2).const_mul 2)).const_mul (-2)
  unfold boundary gap
  convert hd using 1
  norm_num [Pi.div_apply]
  field_simp
  ring

/-- Annular energy identity before multiplication by the constant angular volume. -/
theorem integral_gap {a b : ℝ} {H p t : ℝ → ℝ}
    (hv : ∀ v ∈ Set.uIcc a b, 0 < v)
    (hH : ∀ v ∈ Set.uIcc a b, HasDerivAt H (p v) v)
    (hp : ∀ v ∈ Set.uIcc a b, HasDerivAt p (t v) v)
    (ht : ContinuousOn t (Set.uIcc a b)) :
    (∫ v in a..b, v * gap (-t v / 2) ((1 / 2 - H v / v) / v)
      ((H v / v - p v) / (4 * v))) =
        2 * (boundary (p a) (H a / a) - boundary (p b) (H b / b)) := by
  have hcH : ContinuousOn H (Set.uIcc a b) :=
    fun v h => (hH v h).continuousAt.continuousWithinAt
  have hcp : ContinuousOn p (Set.uIcc a b) :=
    fun v h => (hp v h).continuousAt.continuousWithinAt
  have hn : ∀ v ∈ Set.uIcc a b, v ≠ 0 := fun v h => (hv v h).ne'
  have hz := hcH.div continuousOn_id hn
  have hA := ht.neg.div_const 2
  have hB := ((continuousOn_const (c := (1 / 2 : ℝ))).sub hz).div continuousOn_id hn
  have hC := (hz.sub hcp).div (continuousOn_const.mul continuousOn_id)
    (fun v h => mul_ne_zero (show (4 : ℝ) ≠ 0 by norm_num) (hn v h))
  have hc : ContinuousOn (fun v => v * gap (-t v / 2) ((1 / 2 - H v / v) / v)
      ((H v / v - p v) / (4 * v))) (Set.uIcc a b) := by
    unfold gap
    exact continuousOn_id.mul ((continuousOn_const.mul (((hA.pow 2).add (hB.pow 2)).add
      (continuousOn_const.mul (hC.pow 2)))).sub
        ((continuousOn_const.mul ((hA.add hB).add (continuousOn_const.mul hC))).pow 2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v h => hasDerivAt_boundary (hn v h) (hH v h) (hp v h))
      hc.intervalIntegrable]
  ring

/-- When the curvature entries have Cao's three moment values, the squared
norm ratio is the sum of the squares of the three probabilities. -/
theorem moment_ratio {S : ℝ} (hS : 0 < S) (a b c : ℝ)
    (hs : a + b + c = 1) :
    let A := S * c / 2
    let B := S * a / 2
    let C := S * b / 8
    2 * (A + B + 4 * C) = S ∧
      4 * (A ^ 2 + B ^ 2 + 16 * C ^ 2) / S ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  dsimp only
  constructor
  · linear_combination S * hs
  · field_simp
    ring

/-- Strict concentration of an ordered triple with fixed sum. Allows ties
in the first triple, including the uniform distribution at the tip. -/
theorem sum_squares_increases {a b c x y z : ℝ}
    (hab : b ≤ a) (hbc : c ≤ b) (hxy : y < x) (hyz : z < y)
    (hl : a < x) (hr : z < c) (hs : x + y + z = a + b + c) :
    a ^ 2 + b ^ 2 + c ^ 2 < x ^ 2 + y ^ 2 + z ^ 2 := by
  have h₁ := mul_pos (sub_pos.mpr hl) (sub_pos.mpr (add_lt_add_of_lt_of_le hxy hab))
  have h₂ := mul_pos (sub_pos.mpr hr) (sub_pos.mpr (add_lt_add_of_lt_of_le hyz hbc))
  linear_combination h₁ + h₂ - (y + b) * hs

/-- The total defect in units of π² for the two limiting pairs of Cao's profile. -/
theorem cao_defect :
    128 * (boundary (1 / 2) (1 / 2) - boundary 0 0) = -96 := by
  norm_num [boundary]

/-- The polynomial in the inverse radial variable for the
Feldman–Ilmanen–Knopf surface, with r denoting the positive square root of two. -/
def fikPolynomial (r u : ℝ) : ℝ :=
  1 + 2 * r * u + 6 * u ^ 2 + 6 * r * u ^ 3 + 6 * u ^ 4

/-- Evaluate the scalar and the squared norm ratio from the three sectional entries. -/
theorem fik_ratio {r d u : ℝ} (hr : r ^ 2 = 2) (hd : 0 < d) (hu : 0 < u) :
    let A := 2 * d * u ^ 3
    let B := 2 * d * u * (1 + r * u + u ^ 2)
    let C := -d * u ^ 2 * (r + 2 * u) / 2
    2 * (A + B + 4 * C) = 4 * d * u ∧
      4 * (A ^ 2 + B ^ 2 + 16 * C ^ 2) / (4 * d * u) ^ 2 = fikPolynomial r u := by
  dsimp only
  constructor
  · ring
  · rw [div_eq_iff (by positivity)]
    unfold fikPolynomial
    linear_combination 32 * d ^ 2 * u ^ 4 * hr

/-- The polynomial is strictly increasing in the nonnegative inverse radial variable. -/
theorem fik_strictMono {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (fikPolynomial r) (Set.Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  unfold fikPolynomial
  gcongr

/-- The total defect in units of π² from the zero section to the conical end. -/
theorem fik_defect {r : ℝ} (hr : r ^ 2 = 2) :
    128 * (boundary (1 / 2) 0 - boundary (r / 4) (r / 4)) = 16 * (6 * r - 5) := by
  unfold boundary
  linear_combination -24 * hr

end RicciFlow.Geometry.RadialEnergy
