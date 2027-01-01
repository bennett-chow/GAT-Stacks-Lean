/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian changes of mean and metric products

The heat and compactness arguments in the text supply the analytic bounds.
Here we check the cancellation, optimization and the metric construction.
The metric construction uses an arbitrary real inner product space for the
first coordinate and a general metric space for the ambient slice.
-/

namespace RicciFlow.Bamler.HeatProduct

open MeasureTheory
open scoped RealInnerProductSpace
section
variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- The shift in the mean has the stated normalizing constant. -/
-- BEGIN READER shift
theorem shift (x m b : P) (t : ℝ) :
    ‖x - (m + (2 * t) • b)‖ ^ 2 =
      ‖x - m‖ ^ 2 - 4 * t * (⟪b, x - m⟫ - t * ‖b‖ ^ 2) := by
  rw [← sub_sub, norm_sub_sq_real, real_inner_smul_right, real_inner_comm,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring
-- END READER shift

/-- An error in a cross derivative enters linearly after normalization. -/
-- BEGIN READER normalization
theorem normalization (M b g D p Z : ℝ) :
    Z * (D - M * g) - (Z * (p - b * g)) =
      Z * (D - p) + Z * (b - M) * g := by
  ring
-- END READER normalization

/-- A quadratic estimate for the smoothed norm used in Kato's inequality. -/
-- BEGIN READER smooth_norm
theorem smooth_norm (a b c e : ℝ) (he : 0 ≤ e) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a * b) : 0 ≤ (a + e) * b - c ^ 2 := by
  nlinarith
-- END READER smooth_norm

/-- The exact cancellation for a moving tilt, with both errors retained. -/
-- BEGIN READER cancel
theorem cancel (g V : E) (a p : P) (r : ℝ) :
    ‖r • g + V‖ ^ 2 + ‖r • p‖ ^ 2 =
      r ^ 2 * ‖g‖ ^ 2 + ‖a‖ ^ 2 +
        (‖V‖ ^ 2 - ‖a - r • p‖ ^ 2) +
        2 * r * (⟪g, V⟫ - ⟪p, a - r • p⟫) := by
  rw [norm_add_sq_real, norm_sub_sq_real, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm p a]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring
-- END READER cancel

/-- The two errors may be estimated on the one vector selected by the test. -/
-- BEGIN READER joint_bound
theorem joint_bound (g V : E) (a p : P) (r e d : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1)
    (hd : 0 ≤ d) (he : ‖V‖ ^ 2 - ‖a - r • p‖ ^ 2 ≤ e)
    (hc : ⟪g, V⟫ - ⟪p, a - r • p⟫ ≤ d) :
    ‖r • g + V‖ ^ 2 + ‖r • p‖ ^ 2 ≤ ‖g‖ ^ 2 + ‖a‖ ^ 2 + e + 2 * d := by
  rw [cancel g V a p r]
  have h : r ^ 2 * ‖g‖ ^ 2 ≤ ‖g‖ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  linarith [mul_le_mul_of_nonneg_left hc hr, mul_le_mul_of_nonneg_right hu hd]
-- END READER joint_bound

/-- Choose the coefficient of the added affine function, including the zero case. -/
-- BEGIN READER optimize
theorem optimize (a D : ℝ) (v : P) (hv : ‖v‖ ^ 2 ≤ D)
    (h : ∀ z : P, (a + ⟪z, v⟫) ^ 2 ≤ (1 + ‖z‖ ^ 2) * D) :
    a ^ 2 + ‖v‖ ^ 2 ≤ D := by
  by_cases ha : a = 0
  · simpa [ha] using hv
  have hh := h (a⁻¹ • v)
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs] at hh
  field_simp at hh
  exact (div_le_div_iff_of_pos_right (by positivity : 0 < a ^ 2)).mp hh
-- END READER optimize

/-- Removing the change of first coordinate leaves a nonnegative squared cost. -/
-- BEGIN READER residual
theorem residual (a D H W : ℝ) (h : a ^ 2 + H ^ 2 ≤ D ^ 2 + W ^ 2) :
    a ^ 2 ≤ D ^ 2 - H ^ 2 + W ^ 2 := by
  linarith
-- END READER residual

/-- An increment of bounded norm with a saturated mean projection must be constant. -/
-- BEGIN READER displacement
theorem displacement {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : Ω → P) (h : P) (hv : ∀ x, ‖v x‖ ≤ ‖h‖)
    (hi : Integrable (fun x => ⟪v x, h⟫) μ)
    (he : ∫ x, ⟪v x, h⟫ ∂μ = ‖h‖ ^ 2) :
    ∀ᵐ x ∂μ, v x = h := by
  have hn : ∀ x, 0 ≤ ‖h‖ ^ 2 - ⟪v x, h⟫ := by
    intro x
    apply sub_nonneg.mpr
    exact (real_inner_le_norm (v x) h).trans (by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hv x) (norm_nonneg _))
  have hc : Integrable (fun _ : Ω => ‖h‖ ^ 2) μ := integrable_const _
  have hz : ∫ x, ‖h‖ ^ 2 - ⟪v x, h⟫ ∂μ = 0 := by
    rw [integral_sub hc hi, he]
    simp
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn (hc.sub hi)).mp hz] with x hx
  have hx' : ‖h‖ ^ 2 - ⟪v x, h⟫ = 0 := hx
  have ht := norm_sub_sq_real (v x) h
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (v x - h), norm_nonneg (v x), hv x]
-- END READER displacement

/-- A fixed likelihood threshold is optimized by selecting its positive side. -/
-- BEGIN READER threshold
theorem threshold (p q c : ℝ) (f : ℝ) (hf : 0 ≤ f) (hf' : f ≤ 1) :
    f * (p - c * q) ≤ max (p - c * q) 0 := by
  rcases le_total (p - c * q) 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos hf h).trans (le_max_right _ _)
  · exact (mul_le_of_le_one_left h hf').trans (le_max_left _ _)
-- END READER threshold

/-- An equality of integrated positive parts detects the optimal decisions. -/
-- BEGIN READER decision_equality
theorem decision_equality {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p f : Ω → ℝ) (c : ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, f x ≤ 1)
    (hi : Integrable (fun x => f x * (p x - c)) μ)
    (hj : Integrable (fun x => max (p x - c) 0) μ)
    (he : ∫ x, f x * (p x - c) ∂μ = ∫ x, max (p x - c) 0 ∂μ) :
    ∀ᵐ x ∂μ, f x * (p x - c) = max (p x - c) 0 := by
  have hl : ∀ x, f x * (p x - c) ≤ max (p x - c) 0 := by
    intro x
    simpa using threshold (p x) 1 c (f x) (hf x) (hg x)
  have hn : ∀ x, 0 ≤ max (p x - c) 0 - f x * (p x - c) :=
    fun x => sub_nonneg.mpr (hl x)
  have hz : ∫ x, max (p x - c) 0 - f x * (p x - c) ∂μ = 0 := by
    rw [integral_sub hj hi, he, sub_self]
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn (hj.sub hi)).mp hz] with x hx
  exact (sub_eq_zero.mp hx).symm
-- END READER decision_equality

/-- The support of a relation preserving distances is single valued. -/
-- BEGIN READER unique
theorem unique {X : Type*} [MetricSpace X] (x y : X) (h : dist x y ^ 2 = 0) :
    x = y := by
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := x) (y := y)])
-- END READER unique

/-- Opposite changes of mean give both inequalities needed for a metric identity. -/
-- BEGIN READER reverse
theorem reverse (A B d D : ℝ) (hf : A ≤ B - d + D) (hb : B ≤ A - D + d) :
    A = B - d + D := by
  linarith
-- END READER reverse

end

variable {X P : Type*} [MetricSpace X] [NormedAddCommGroup P]

/-- A coordinate replacement with the original value fixes the point. -/
-- BEGIN READER unchanged
theorem unchanged (F : X → P) (R : X → P → X)
    (hd : ∀ x y a b, dist (R x a) (R y b) ^ 2 =
      dist x y ^ 2 - ‖F x - F y‖ ^ 2 + ‖a - b‖ ^ 2)
    (h : ∀ x, dist (R x (F x)) x = 0) (x : X) (a b : P) :
    dist (R x a) (R x b) = ‖a - b‖ ∧ R x (F x) = x := by
  have H := hd x x a b
  simp only [dist_self, sub_self, norm_zero] at H
  exact ⟨by nlinarith [dist_nonneg (x := R x a) (y := R x b), norm_nonneg (a - b)],
    dist_eq_zero.mp (h x)⟩
-- END READER unchanged

/-- Replacing the coordinate a second time forgets the first replacement. -/
-- BEGIN READER twice
theorem twice (F : X → P) (R : X → P → X)
    (hf : ∀ x a, F (R x a) = a) (hi : ∀ x, R x (F x) = x)
    (hd : ∀ x y a b, dist (R x a) (R y b) ^ 2 =
      dist x y ^ 2 - ‖F x - F y‖ ^ 2 + ‖a - b‖ ^ 2) (x : X) (a b : P) :
    R (R x a) b = R x b := by
  apply unique
  rw [hd, hf]
  have hx : dist (R x a) x ^ 2 = ‖a - F x‖ ^ 2 := by
    calc
      _ = dist (R x a) (R x (F x)) ^ 2 := by rw [hi]
      _ = _ := by simp [hd]
  simp [hx]
-- END READER twice

/-- Global product coordinates with the actual zero fiber and its induced distance. -/
-- BEGIN READER product
theorem product (F : X → P) (R : X → P → X)
    (hf : ∀ x a, F (R x a) = a) (hi : ∀ x, R x (F x) = x)
    (hd : ∀ x y a b, dist (R x a) (R y b) ^ 2 =
      dist x y ^ 2 - ‖F x - F y‖ ^ 2 + ‖a - b‖ ^ 2) :
    ∃ C : X → P × {x : X // F x = 0}, Function.Bijective C ∧
      ∀ x y, dist x y ^ 2 = ‖(C x).1 - (C y).1‖ ^ 2 + dist (C x).2 (C y).2 ^ 2 := by
  let C : X → P × {x : X // F x = 0} := fun x => (F x, ⟨R x 0, hf x 0⟩)
  let D : P × {x : X // F x = 0} → X := fun p => R p.2.val p.1
  have hl : Function.LeftInverse D C := fun x =>
    (twice F R hf hi hd x 0 (F x)).trans (hi x)
  have hr : Function.RightInverse D C := by
    rintro ⟨a, ⟨x, hx⟩⟩
    apply Prod.ext
    · exact hf x a
    · apply Subtype.ext
      change R (R x a) 0 = x
      rw [twice F R hf hi hd]
      exact hx ▸ hi x
  refine ⟨C, ⟨hl.injective, hr.surjective⟩, fun x y => ?_⟩
  change dist x y ^ 2 = ‖F x - F y‖ ^ 2 + dist (R x 0) (R y 0) ^ 2
  rw [hd, sub_self, norm_zero]
  ring
-- END READER product

end RicciFlow.Bamler.HeatProduct
