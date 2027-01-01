/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smooth diffusion products

The main finite-dimensional calculation is the bound for an arbitrary number
of mixed Hessian columns. It uses one multiplier for all heights. We also record
the first-column estimate, the normal block, the recovery identity for the rate,
and several scalar steps separating successive powers. The geometric and analytic
hypotheses are discussed in the text.
-/

noncomputable section

namespace RicciFlow.Bamler.SmoothProducts

open scoped RealInnerProductSpace

/-- The part of a positive Hessian cost which is lost on releasing the
first column is bounded using just one vector. -/
-- BEGIN READER column_stability
theorem column_stability {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m D k C : ℝ} {v y : E} (hm : 0 < m) (hv : ‖v‖ ≤ C)
    (hD : k + m * ‖y‖ ^ 2 - 2 * ⟪v, y⟫ ≤ D) :
    k - C ^ 2 / m ≤ D := by
  have h := (real_inner_le_norm v y).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg y))
  have h' : 0 ≤ m * (D - k - m * ‖y‖ ^ 2 + 2 * C * ‖y‖) :=
    mul_nonneg hm.le (by linarith)
  rw [sub_le_comm, le_div_iff₀ hm]
  nlinarith only [h', sq_nonneg (m * ‖y‖ - C)]
-- END READER column_stability

/-- The quantitative implication of a successful product test at one size. -/
-- BEGIN READER product_shortfall
theorem product_shortfall {n a b D : ℝ} (hn : 0 < n) (hgap : a - b ≤ D)
    (htest : 0 ≤ (1 - 1 / n) * b + a / n) : -(D / n) ≤ b := by
  field_simp at htest ⊢
  nlinarith
-- END READER product_shortfall

/-- The exact cost of one strengthened square at a single latitude, written
without any minimization or choice of a frame. -/
-- BEGIN READER rotation_square
theorem rotation_square (k u h d a r w q : ℝ) (hq : 0 < q) (hr : 0 ≤ r) :
    let Q := q * k ^ 2 + u ^ 2
    let l := r * w / (1 + r * Q)
    h ^ 2 / q + d ^ 2 + r * (h * k + d * u) ^ 2 -
        2 * r * w * (h * k + d * u) + a =
      a - (r * w) ^ 2 * Q / (1 + r * Q) +
      (h - q * k * l) ^ 2 / q + (d - u * l) ^ 2 +
      r * (h * k + d * u - Q * l) ^ 2 := by
  dsimp
  have hQ : 0 < 1 + r * (q * k ^ 2 + u ^ 2) := by positivity
  field_simp
  ring
-- END READER rotation_square

/-- Increasing the argument of the loss by a nonnegative amount increases
the loss by at most that amount. -/
-- BEGIN READER loss_increment
theorem loss_increment {x y r : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hr : 0 ≤ r) :
    y / (1 + r * y) - x / (1 + r * x) ≤ y - x := by
  have h1 : 1 ≤ 1 + r * y := by linarith [mul_nonneg hr (hx.trans hy)]
  have h2 : 1 ≤ 1 + r * x := by linarith [mul_nonneg hr hx]
  have h3 := one_le_mul_of_one_le_of_one_le h1 h2
  rw [div_sub_div _ _ (by linarith : 1 + r * y ≠ 0) (by linarith : 1 + r * x ≠ 0),
    div_le_iff₀ (by positivity : 0 < (1 + r * y) * (1 + r * x))]
  nlinarith only [mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hy)]
-- END READER loss_increment

/-- A finite positive penalty can be replaced by a linear expression.
The version at infinite penalty follows by setting both arguments to zero
except for the multiplier. -/
-- BEGIN READER dual_penalty
theorem dual_penalty (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    2 * y * x - 1 / t * y ^ 2 ≤ t * x ^ 2 := by
  field_simp
  nlinarith only [sq_nonneg (t * x - y)]
-- END READER dual_penalty

/-- Cost of one coordinate. -/
-- BEGIN READER square_bound
theorem square_bound (h b : ℝ) {a : ℝ} (ha : 0 < a) :
    -(b ^ 2 / a) ≤ a * h ^ 2 - 2 * b * h := by
  field_simp
  nlinarith only [sq_nonneg (a * h - b)]
-- END READER square_bound

/-- Minimize the whole mixed column against the same vector of multipliers
as in every other column. The exceptional entry is in row j. -/
-- BEGIN READER mixed_column
theorem mixed_column {ι : Type*} [Fintype ι] (j : ι) (h y : ι → ℝ) (U v : ℝ)
    {a : ℝ} (ha : 0 < a) :
    -(v ^ 2 * (U ^ 2 - 2 * U * y j + ∑ i, y i ^ 2) / a) ≤
      a * (∑ i, h i ^ 2) - 2 * U * v * h j + 2 * v * ∑ i, y i * h i := by
  classical
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    square_bound (h i) (v * ((if i = j then U else 0) - y i)) ha)
  have hleft : ∀ i, (v * ((if i = j then U else 0) - y i)) ^ 2 =
      (if i = j then v ^ 2 * (U ^ 2 - 2 * U * y j) else 0) + v ^ 2 * y i ^ 2 := by
    intro i
    split <;> first | subst i; ring | ring
  have hright : ∀ i, 2 * (v * ((if i = j then U else 0) - y i)) * h i =
      (if i = j then 2 * U * v * h j else 0) - 2 * v * (y i * h i) := by
    intro i
    split <;> first | subst i; ring | ring
  simp only [hleft, hright, Finset.sum_neg_distrib, ← Finset.sum_div,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hs
  convert hs using 1 <;> ring
-- END READER mixed_column

/-- The other columns use the same estimate with no exceptional entry. -/
-- BEGIN READER normal_column
theorem normal_column {ι : Type*} [Fintype ι] (j : ι) (d y : ι → ℝ) (r : ℝ) :
    -(r ^ 2 * ∑ i, y i ^ 2) ≤ (∑ i, d i ^ 2) + 2 * r * ∑ i, y i * d i := by
  simpa using mixed_column j d y 0 r (by norm_num : (0 : ℝ) < 1)
-- END READER normal_column


/-- Combine all the columns belonging to one factor. Here d is a column
of the normal block and h is a column of the mixed block. The two inequalities
on heights are scalar and do not depend on v or r. -/
-- BEGIN READER one_factor
theorem one_factor {ι : Type*} [Fintype ι] (j : ι) (h d y : ι → ℝ)
    (x v r U C J z D : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hf : D ≤ C - (U ^ 2 - 2 * U * y j + ∑ i, y i ^ 2) / (2 + t) - z)
    (hg : D ≤ C + J - U ^ 2 / (1 + t) - (∑ i, y i ^ 2) - z) :
    (v ^ 2 + r ^ 2) * (D + z) ≤
      (v ^ 2 + r ^ 2) * C + r ^ 2 * J +
      ((1 + t) * x ^ 2 + 2 * U * r * x) +
      ((2 + t) * (∑ i, h i ^ 2) - 2 * U * v * h j + 2 * v * ∑ i, y i * h i) +
      ((∑ i, d i ^ 2) + 2 * r * ∑ i, y i * d i) := by
  have h1 := mul_le_mul_of_nonneg_left hf (sq_nonneg v)
  have h2 := mul_le_mul_of_nonneg_left hg (sq_nonneg r)
  have h3 := square_bound x (-(U * r)) (by linarith : 0 < 1 + t)
  have h4 := mixed_column j h y U v (by linarith : 0 < 2 + t)
  have h5 := normal_column j d y r
  rw [neg_sq, mul_pow, mul_comm (U ^ 2), mul_div_assoc] at h3
  rw [mul_div_assoc] at h4
  linarith only [h1, h2, h3, h4, h5]
-- END READER one_factor

/-- The dual cost z is paid only once over the whole product. -/
-- BEGIN READER product_lower
theorem product_lower {ι : Type*} [Fintype ι] (v r cost : ι → ℝ) {z D : ℝ}
    (hunit : ∑ i, (v i ^ 2 + r i ^ 2) = 1)
    (h : ∀ i, (v i ^ 2 + r i ^ 2) * (D + z) ≤ cost i) :
    D ≤ (∑ i, cost i) - z := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [← Finset.sum_mul, hunit, one_mul] at hsum
  linarith
-- END READER product_lower

/-- The optimized multiplier separates the two rates. The last square is
the cost of using a common multiplier b at a different height. -/
-- BEGIN READER common_multiplier
theorem common_multiplier (U b C : ℝ) {R n t : ℝ} (hR : 0 < R) (hn : 0 < n)
    (ht : 0 ≤ t) :
    C - U ^ 2 * R + (2 * b * U * R - b ^ 2 * (R + t)) / n =
      C - U ^ 2 * ((1 - 1 / n) * R + (R * t / (R + t)) / n) -
        (R + t) * (b - U * R / (R + t)) ^ 2 / n := by
  have hh : 0 < R + t := by linarith
  field_simp
  ring
-- END READER common_multiplier

/-- The two inverse weights in the multiplier calculation. -/
-- BEGIN READER inverse_weight
theorem inverse_weight {t m : ℝ} (ht : 0 ≤ t) (hm : 2 < m) :
    let R := 1 / (2 + t)
    R * (1 / (m - 2)) / (R + 1 / (m - 2)) = 1 / (m + t) := by
  dsimp
  have h1 : 0 < m - 2 := by linarith
  have h2 : 0 < m + t := by linarith
  have h3 : 0 < 1 / (2 + t) + 1 / (m - 2) := by positivity
  field_simp
  ring
-- END READER inverse_weight

/-- A square loss in the common multiplier has zero derivative at the
height where the multiplier was chosen. -/
-- BEGIN READER envelope_contact
theorem envelope_contact {F A b : ℝ → ℝ} {x a d : ℝ}
    (hF : HasDerivAt F 0 x) (hA : HasDerivAt A a x) (hb : HasDerivAt b d x) :
    HasDerivAt (fun z => F z - A z * (b x - b z) ^ 2) 0 x := by
  simpa using hF.fun_sub (hA.fun_mul ((hb.const_sub (b x)).fun_pow 2))
-- END READER envelope_contact

/-- A fixed multiplier tangent to the optimized bound gives a global
lower bound on any interval where the resulting function is convex. -/
-- BEGIN READER contact_lower_bound
theorem contact_lower_bound {S : Set ℝ} {F A b : ℝ → ℝ} {x a d : ℝ}
    (hF : HasDerivAt F 0 x) (hA : HasDerivAt A a x) (hb : HasDerivAt b d x)
    (h : ConvexOn ℝ S (fun z => F z - A z * (b x - b z) ^ 2))
    (hx : x ∈ S) {z : ℝ} (hz : z ∈ S) :
    F x ≤ F z - A z * (b x - b z) ^ 2 := by
  have hc := envelope_contact hF hA hb
  rcases lt_trichotomy x z with hlt | rfl | hlt
  · have hp := h.le_slope_of_hasDerivAt hx hz hlt hc
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hp
    simpa [sub_nonneg] using hp
  · simp
  · have hp := h.slope_le_of_hasDerivAt hz hx hlt hc
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hp
    simpa [sub_nonpos] using hp
-- END READER contact_lower_bound

/-- The change in the mixed cost when the number of copies grows. -/
-- BEGIN READER size_comparison
theorem size_comparison {a b R L U : ℝ} (ha : 0 < a) (hb : a < b)
    (hu : 0 < U) (hl : L < R) (C : ℝ) :
    C - U ^ 2 * ((1 - 1 / b) * R + L / b) <
      C - U ^ 2 * ((1 - 1 / a) * R + L / a) := by
  rw [sub_lt_sub_iff_left]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have h := one_div_lt_one_div_of_lt ha hb
  rw [div_eq_mul_one_div L, div_eq_mul_one_div L]
  nlinarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr hl)]
-- END READER size_comparison

/-- The change when the transport exponent grows. -/
-- BEGIN READER exponent_comparison
theorem exponent_comparison {x y t : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : x < y) :
    x / (1 + t * x) < y / (1 + t * y) := by
  have hp := hx.trans hy.le
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith
-- END READER exponent_comparison

end RicciFlow.Bamler.SmoothProducts
