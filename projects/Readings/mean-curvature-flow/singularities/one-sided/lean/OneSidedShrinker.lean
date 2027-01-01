/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-sided contact with a shrinking surface

The results below concern compact barrier tests, the paired distance
calculation, the graph comparison, the density-to-mass argument and
translations of a shrinking track. The geometric first variation and
regularity hypotheses are supplied by the written argument.
-/

open Filter Set MeasureTheory
open scoped Topology RealInnerProductSpace

namespace RicciFlow.MeanCurvature


/-- A negative test on the zero tilt planes admits a single finite penalty
working on the entire compact set of point-plane pairs. -/
-- BEGIN READER contact_penalty
theorem contact_penalty {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (a b : Y → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hp : ∀ y, 0 ≤ b y) (hz : ∀ y, b y = 0 → a y < 0) :
    ∃ n : ℕ, ∀ y, a y - n * b y < 0 := by
  by_contra! h
  let K (n : ℕ) := {y | (n : ℝ) * b y ≤ a y}
  have closed (n : ℕ) : IsClosed (K n) :=
    isClosed_le (continuous_const.mul hb) ha
  have mono (n : ℕ) : K (n + 1) ⊆ K n := by
    intro y hy
    exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) (hp y)) hy
  have ne (n : ℕ) : (K n).Nonempty := by
    obtain ⟨y, hy⟩ := h n
    exact ⟨y, sub_nonneg.mp hy⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K mono ne (closed 0).isCompact closed
  have le (n : ℕ) : (n : ℝ) * b y ≤ a y := mem_iInter.mp hy n
  rcases (hp y).eq_or_lt with hzero | hpos
  · have v := le 0
    exact (not_le.mpr (hz y hzero.symm)) (by simpa using v)
  obtain ⟨n, hn⟩ := exists_nat_gt (a y / b y)
  exact (le n).not_gt ((div_lt_iff₀ hpos).mp hn)
-- END READER contact_penalty

/-- The derivative on the positive part of the barrier weight. -/
-- BEGIN READER contact_derivative
theorem contact_derivative (u N s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-N * t) * (u - t) ^ 2)
      (-N * (Real.exp (-N * s) * (u - s) ^ 2) - 2 * Real.exp (-N * s) * (u - s)) s := by
  convert (((hasDerivAt_id' s).const_mul (-N)).exp.mul
    (((hasDerivAt_id' s).const_sub u).pow 2)) using 1
  simp only [Pi.pow_apply]
  ring
-- END READER contact_derivative

/-- Compare the pointwise first variation with the penalized trace. -/
-- BEGIN READER contact_sign
theorem contact_sign (a b w d N : ℝ) (hb : 0 ≤ b) (hw : 0 < w)
    (hd : d ≤ -N * w) (h : a - N * b < 0) : w * a + d * b < 0 := by
  calc
    _ ≤ w * a + (-N * w) * b := add_le_add_right (mul_le_mul_of_nonneg_right hd hb) _
    _ = w * (a - N * b) := by ring
    _ < 0 := mul_neg_of_pos_of_neg hw h
-- END READER contact_sign

/-- An integral first variation cannot vanish if the test has one strict
sign on a set of positive measure and the weak sign elsewhere. -/
-- BEGIN READER contact_test
theorem contact_test {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (p : Y → ℝ) (hi : Integrable p μ) (h : ∀ᵐ x ∂μ, p x ≤ 0)
    (hs : 0 < μ {x | p x < 0}) : (∫ x, p x ∂μ) ≠ 0 := by
  have hp : (0 : Y → ℝ) ≤ᵐ[μ] fun x ↦ -p x :=
    h.mono fun _ hx ↦ neg_nonneg.mpr hx
  have ht : 0 < ∫ x, -p x ∂μ := by
    apply (integral_pos_iff_support_of_nonneg_ae hp hi.neg).2
    apply lt_of_lt_of_le hs
    apply measure_mono
    exact fun _ hx ↦ neg_ne_zero.mpr (ne_of_lt hx)
  rw [integral_neg] at ht
  exact (neg_pos.mp ht).ne
-- END READER contact_test

/-- At the minimizing pair, compare with a single fixed pair. Here d₀
is its distance, u its squared radius, and s is the new square root gap. -/
-- BEGIN READER contact_tilt
theorem contact_tilt {k R u s d₀ a : ℝ} (hr : 0 < R) (hk : 0 ≤ k)
    (hu : 2 * u ≤ R ^ 2) (hpair : k ^ 2 * (R ^ 2 - u) ^ 2 ≤ d₀)
    (hs : s ≤ k * R ^ 2) (ha : a ≤ 4 * k * R * s)
    (hbig : 32 * d₀ < R) : a < 1 / 2 := by
  have hx : R ^ 2 ≤ 2 * (R ^ 2 - u) := by linarith
  have hq := pow_le_pow_left₀ (sq_nonneg R) hx 2
  have h : k ^ 2 * R ^ 4 ≤ 4 * d₀ := by
    nlinarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg k), hpair]
  apply lt_of_mul_lt_mul_right _ hr.le
  have hm : a * R ≤ 4 * k ^ 2 * R ^ 4 := by
    calc
      _ ≤ (4 * k * R * s) * R := mul_le_mul_of_nonneg_right ha hr.le
      _ = (4 * k * R ^ 2) * s := by ring
      _ ≤ (4 * k * R ^ 2) * (k * R ^ 2) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring
  linarith
-- END READER contact_tilt

/-- Paired trace calculation with the drift contribution. The variable s
is the square root of the distance, so the denominator is 2s³. -/
-- BEGIN READER contact_trace
theorem contact_trace {k R s r c : ℝ} (hk : 0 < k) (hs : 0 < s)
    (hr : 0 ≤ r) (hR : 16 < R ^ 2) (h : s = k * (R ^ 2 - r))
    (hcos : 1 / 3 ≤ c) (hle : c ≤ 1) :
    (2 * (1 - c) - 3 / 2 * (1 - c ^ 2)) / (2 * s ^ 3) -
      s / 4 + k * (4 - r) < 0 := by
  have hn : 2 * (1 - c) - 3 / 2 * (1 - c ^ 2) ≤ 0 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hcos)]
  have hd := div_nonpos_of_nonpos_of_nonneg hn (show 0 ≤ 2 * s ^ 3 by positivity)
  nlinarith [mul_pos hk (sub_pos.mpr hR), mul_nonneg hk.le hr]
-- END READER contact_trace

/-- At a stationary x, one can replace the induced derivative of the
chosen lift by the intrinsic drift, even for tilted tangent planes. -/
-- BEGIN READER contact_drift
theorem contact_drift {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p q u v : V) (h : ∀ w : V, ⟪p, w⟫ + ⟪q, w⟫ = 0) :
    ⟪p, u⟫ - ⟪p, v⟫ = ⟪q, v - u⟫ := by
  rw [inner_sub_right]
  linarith [h u, h v]
-- END READER contact_drift

/-- In horizontal coordinates, the inverse graph metric is bounded below
by the Euclidean metric divided by one plus the squared slope. -/
-- BEGIN READER contact_elliptic
theorem contact_elliptic (p q u v : ℝ) :
    (u ^ 2 + v ^ 2) / (1 + p ^ 2 + q ^ 2) ≤
      u ^ 2 + v ^ 2 - (p * u + q * v) ^ 2 / (1 + p ^ 2 + q ^ 2) := by
  have hd : 0 < 1 + p ^ 2 + q ^ 2 := by positivity
  rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hd]
  nlinarith only [sq_nonneg (q * u - p * v)]
-- END READER contact_elliptic

/-- Quadratic growth of the Hessian term defeats the linear errors in a
fixed annulus. The common exponential and the perturbation are positive. -/
-- BEGIN READER contact_bump
theorem contact_bump {a c C E : ℝ} (ha : 0 < a) (h : C < 4 * a * c)
    (he : 0 < E) : 0 < E * (4 * a ^ 2 * c - C * a) := by
  apply mul_pos he
  nlinarith only [mul_lt_mul_of_pos_right h ha]
-- END READER contact_bump

/-- Double counting balls for two finite measures, for instance the wall
restricted to a compact patch and the second measure on a neighborhood.
The kernel can incorporate normalization by the area of the planar disk. -/
-- BEGIN READER contact_balls
theorem contact_balls {Y : Type*} [MeasurableSpace Y] {μ ν : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (f : Y → Y → ℝ) (a b : ℝ)
    (hf : Integrable (Function.uncurry f) (μ.prod ν))
    (hl : ∀ᵐ x ∂μ, a ≤ ∫ y, f x y ∂ν)
    (hr : ∀ᵐ y ∂ν, (∫ x, f x y ∂μ) ≤ b) :
    μ.real univ * a ≤ ν.real univ * b := by
  calc
    _ = ∫ _ : Y, a ∂μ := by rw [integral_const, smul_eq_mul]
    _ ≤ ∫ x, ∫ y, f x y ∂ν ∂μ :=
      integral_mono_ae (integrable_const a) hf.integral_prod_left hl
    _ = ∫ y, ∫ x, f x y ∂μ ∂ν := integral_integral_swap hf
    _ ≤ ∫ _ : Y, b ∂ν :=
      integral_mono_ae hf.integral_prod_right (integrable_const b) hr
    _ = _ := by rw [integral_const, smul_eq_mul]
-- END READER contact_balls

/-- Recover the sharp comparison on the compact patch when both local
area-ratio bounds tend to one and the neighborhoods shrink to the patch. -/
-- BEGIN READER contact_comparison
theorem contact_comparison (s v : ℝ) (a b m : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝 1)) (hb : Tendsto b atTop (𝓝 1))
    (hm : Tendsto m atTop (𝓝 v))
    (h : ∀ᶠ n in atTop, s * a n ≤ m n * b n) : s ≤ v := by
  simpa using le_of_tendsto_of_tendsto (ha.const_mul s) (hm.mul hb) h
-- END READER contact_comparison

/-- A one-sided displacement on arbitrarily short positive scales has
nonnegative normal speed. The errors are already divided by the scale. -/
-- BEGIN READER contact_speed
theorem contact_speed (b : ℝ) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, 0 ≤ b + e n) : 0 ≤ b := by
  simpa using ge_of_tendsto (he.const_add b) h
-- END READER contact_speed

/-- With a spatial shift present, the parabolic time shift makes no
contribution to the first-order normal speed. -/
-- BEGIN READER contact_parabolic
theorem contact_parabolic (s r : ℕ → ℝ) (t : ℝ)
    (hs : Tendsto s atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 1))
    (h : ∀ᶠ n in atTop, s n ≠ 0 ∧ 0 < r n ∧ (r n) ^ 2 = 1 + t * (s n) ^ 2) :
    Tendsto (fun n ↦ (r n - 1) / s n) atTop (𝓝 0) := by
  have hl : Tendsto (fun n ↦ t * s n / (r n + 1)) atTop (𝓝 0) := by
    have ht := (hs.const_mul t).div (hr.add_const 1) (by norm_num)
    rw [mul_zero, zero_div] at ht
    exact ht
  apply hl.congr'
  filter_upwards [h] with n hn
  have ha : 0 < r n + 1 := by linarith [hn.2.1]
  rw [div_eq_div_iff ha.ne' hn.1]
  nlinarith [hn.2.2]
-- END READER contact_parabolic

/-- A pure time displacement is read at second order. -/
-- BEGIN READER contact_clock
theorem contact_clock {s r t h : ℝ} (hs : 0 < s) (hr : 0 < r)
    (he : r ^ 2 = 1 + t * s ^ 2) (hn : 0 ≤ (r - 1) * (2 * h)) :
    0 ≤ t * h := by
  have hm := mul_nonneg hn (show 0 ≤ r + 1 by linarith)
  have hi : (r - 1) * (2 * h) * (r + 1) = t * h * (2 * s ^ 2) := by
    linear_combination 2 * h * he
  exact nonneg_of_mul_nonneg_left (hi ▸ hm) (by positivity)
-- END READER contact_clock

/-- Transition in the translated sphere illustration. Time shift one
and spatial shift two thirds give tangency at scale three quarters. -/
-- BEGIN READER contact_spheres
theorem contact_spheres {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (he : r ^ 2 = 1 + s ^ 2) :
    2 + (2 / 3) * s ≤ 2 * r ↔ 3 / 4 ≤ s := by
  have hpos : 0 < 2 * r + (2 + (2 / 3) * s) := by linarith
  have iden : (2 * r - (2 + (2 / 3) * s)) * (2 * r + (2 + (2 / 3) * s)) =
      (32 / 9) * s * (s - 3 / 4) := by nlinarith
  rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_right hpos, iden,
    mul_nonneg_iff_of_pos_left (show 0 < 32 / 9 * s by positivity), sub_nonneg]
-- END READER contact_spheres

end RicciFlow.MeanCurvature
