/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrated tests for weak mean curvature flow

These lemmas isolate the time summation, scalar estimates and limit arguments.
The geometric first variation, construction of cutoffs, regularity hypotheses and
almost-everywhere identification of surface measures belong to the exposition.
-/

open Filter MeasureTheory
open scoped Topology

namespace RicciFlow.MeanCurvature

-- BEGIN READER brakke_budget
theorem brakke_budget (m cost : ℝ → ℝ)
    (h : ∀ s t, s ≤ t → m t - m s ≤ cost t - cost s) :
    Antitone (fun t => m t - cost t) := by
  intro s t hst
  change m t - cost t ≤ m s - cost s
  linarith [h s t hst]
-- END READER brakke_budget

-- BEGIN READER brakke_partition
theorem brakke_partition (n : ℕ) (m old flux update : ℕ → ℝ)
    (frozen : ∀ i < n, old i - m i ≤ flux i)
    (changeTest : ∀ i < n, m (i + 1) - old i = update i) :
    m n - m 0 ≤ ∑ i ∈ Finset.range n, (flux i + update i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := ih (fun i hi => frozen i (Nat.lt_succ_of_lt hi))
      (fun i hi => changeTest i (Nat.lt_succ_of_lt hi))
    linarith [frozen n (Nat.lt_succ_self n), changeTest n (Nat.lt_succ_self n)]
-- END READER brakke_partition

-- BEGIN READER brakke_time_test
theorem brakke_time_test (a b F D : ℝ) (flux update : ℕ → ℝ)
    (bound : ∀ n, b - a ≤ flux n + update n)
    (hf : Tendsto flux atTop (𝓝 F)) (hd : Tendsto update atTop (𝓝 D)) :
    b - a ≤ F + D := by
  exact ge_of_tendsto (hf.add hd) (Eventually.of_forall bound)
-- END READER brakke_time_test

-- BEGIN READER brakke_normal_speed
theorem brakke_normal_speed (c d : ℝ) (test : ∀ k : ℝ, k * d ≤ c) :
    d = 0 := by
  by_contra h
  have hle := test ((c + 1) / d)
  rw [div_mul_cancel₀ _ h] at hle
  linarith
-- END READER brakke_normal_speed

-- BEGIN READER brakke_shell
theorem brakke_shell (w z g L : ℝ) (hw : 0 ≤ w) (hz : w ≤ z)
    (hg : 0 ≤ g) (hL : L ≤ 3 * g) :
    3 * w ^ 2 * L - 6 * w * (4 * z * g) ≤ 0 := by
  have h := mul_le_mul_of_nonneg_left hL (show 0 ≤ 3 * w ^ 2 from
    mul_nonneg (by norm_num) (sq_nonneg w))
  have k := mul_le_mul_of_nonneg_right hz (mul_nonneg hw hg)
  linarith [mul_nonneg (sq_nonneg w) hg]
-- END READER brakke_shell

-- BEGIN READER brakke_gaussian_square
theorem brakke_gaussian_square (h z q a : ℝ)
    (split : q = a + z ^ 2) :
    (1 - q - 2 * z * h - h ^ 2) - (1 - a)
      = -(h + z) ^ 2 := by
  rw [split]
  ring
-- END READER brakke_gaussian_square

-- BEGIN READER brakke_terminal_loss
theorem brakke_terminal_loss (m c : ℝ) (hm : 0 ≤ m) (hc : 0 ≤ c)
    (hu : c ≤ 1) : 0 ≤ c * m ∧ c * m ≤ m := by
  exact ⟨mul_nonneg hc hm, mul_le_of_le_one_left hm hu⟩
-- END READER brakke_terminal_loss

-- BEGIN READER brakke_cutoff_error
theorem brakke_cutoff_error {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (E : ℕ → α → ℝ) (g r : α → ℝ) (δ : ℕ → ℝ)
    (hmeas : ∀ n, AEStronglyMeasurable (E n) μ) (hint : Integrable g μ)
    (bound : ∀ n, ∀ᵐ x ∂μ, ‖E n x‖ ≤ g x)
    (pos : ∀ᵐ x ∂μ, 0 < r x) (small : Tendsto δ atTop (𝓝 0))
    (off : ∀ᵐ x ∂μ, ∀ n, δ n < r x → E n x = 0) :
    Tendsto (fun n => ∫ x, E n x ∂μ) atTop (𝓝 0) := by
  have lim : ∀ᵐ x ∂μ, Tendsto (fun n => E n x) atTop (𝓝 ((fun _ : α => (0 : ℝ)) x)) := by
    filter_upwards [pos, off] with x hx hx'
    apply tendsto_const_nhds.congr'
    filter_upwards [small.eventually (gt_mem_nhds hx)] with n hn
    exact (hx' n hn).symm
  simpa using tendsto_integral_of_dominated_convergence g hmeas hint bound lim
-- END READER brakke_cutoff_error

-- BEGIN READER brakke_no_drop
theorem brakke_no_drop (a b : ℝ) (lhs rhs err : ℕ → ℝ)
    (cut : ∀ n, lhs n = rhs n + err n)
    (hl : Tendsto lhs atTop (𝓝 a)) (hr : Tendsto rhs atTop (𝓝 b))
    (he : Tendsto err atTop (𝓝 0)) : a = b := by
  have h := hr.add he
  rw [add_zero] at h
  exact tendsto_nhds_unique hl (h.congr (fun n => (cut n).symm))
-- END READER brakke_no_drop

-- BEGIN READER brakke_squeeze
theorem brakke_squeeze (m area : ℝ → ℝ) (t : ℝ)
    (before : ∃ s < t, m s = area s)
    (after : ∃ u > t, m u = area u)
    (ineq : ∀ x y, x ≤ y → m y - m x ≤ area y - area x) :
    m t = area t := by
  obtain ⟨s, hs, es⟩ := before
  obtain ⟨u, hu, eu⟩ := after
  linarith [ineq s t hs.le, ineq t u hu.le]
-- END READER brakke_squeeze

-- BEGIN READER brakke_gaussian_gain
theorem brakke_gaussian_gain (k l c : ℝ) :
    k ^ 2 + l ^ 2 -
      (3 * k ^ 2 + 2 * k * l + 3 * l ^ 2 - 2 * c * (k + l) + c ^ 2) / 4 =
    (k ^ 2 + l ^ 2) / 2 - (c - (k + l)) ^ 2 / 4 := by
  ring
-- END READER brakke_gaussian_gain

-- BEGIN READER brakke_curvature_scale
theorem brakke_curvature_scale (r b : ℝ) (hb : 0 < b)
    (maximum : (1 - 2 * b) * b ≤ (1 / 2 - r ^ 2 / 16) * b) :
    1 / 4 + r ^ 2 / 32 ≤ b := by
  have h := (mul_le_mul_iff_left₀ hb).mp maximum
  linarith
-- END READER brakke_curvature_scale

-- BEGIN READER brakke_local_bending
theorem brakke_local_bending (r a d : ℝ) (ha : 0 < a)
    (hd : 0 ≤ d) (hs : d * a ≤ 1)
    (scale : 1 / 4 + r ^ 2 / 32 ≤ a ^ 2) :
    (r + d) ^ 2 - r ^ 2 ≤ 16 := by
  have h : 1 / 2 ≤ a := by nlinarith [sq_nonneg r]
  have e : d ≤ 2 := by nlinarith [mul_nonneg hd (sub_nonneg.mpr h)]
  have q : r ≤ 6 * a := by
    by_contra! bad
    nlinarith [mul_pos (sub_pos.mpr bad) (show 0 < r + 6 * a by linarith)]
  nlinarith [mul_nonneg hd (sub_nonneg.mpr q)]
-- END READER brakke_local_bending

end RicciFlow.MeanCurvature
