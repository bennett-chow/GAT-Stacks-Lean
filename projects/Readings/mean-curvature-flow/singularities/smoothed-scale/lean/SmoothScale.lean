/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parabolic smoothing of the local scale

The geometric input is a positive scale on the source and a kernel of
controlled support. We differentiate in one observation variable, and
compute the weighted time profile on the limiting plane.
-/

open Filter MeasureTheory
open scoped Topology

namespace RicciFlow.MeanCurvature

-- BEGIN READER smoothScale_support
theorem smoothScale_support (r q d : ℝ) (hq : 0 < q) (close : |q - r| ≤ d)
    (reach : d ≤ q / 64) :
    9 / 10 * r ≤ q ∧ q ≤ 11 / 10 * r ∧ d < r / 32 := by
  obtain ⟨lo, hi⟩ := abs_le.mp close
  refine ⟨?_, ?_, ?_⟩ <;> linarith
-- END READER smoothScale_support

-- BEGIN READER smoothScale_average
theorem smoothScale_average {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (q w : α → ℝ) (a b : ℝ) (hw : Integrable w μ)
    (hq : Integrable (fun p => q p * w p) μ) (mass : 0 < ∫ p, w p ∂μ)
    (pos : ∀ᵐ p ∂μ, 0 ≤ w p)
    (bounds : ∀ᵐ p ∂μ, 0 < w p → a ≤ q p ∧ q p ≤ b) :
    a ≤ (∫ p, q p * w p ∂μ) / (∫ p, w p ∂μ) ∧
    (∫ p, q p * w p ∂μ) / (∫ p, w p ∂μ) ≤ b := by
  constructor
  · rw [le_div_iff₀ mass, ← integral_const_mul]
    apply integral_mono_ae (hw.const_mul a) hq
    filter_upwards [pos, bounds] with p hp hb
    rcases hp.eq_or_lt with h | h
    · simp [← h]
    · exact mul_le_mul_of_nonneg_right (hb h).1 hp
  · rw [div_le_iff₀ mass, ← integral_const_mul]
    apply integral_mono_ae hq (hw.const_mul b)
    filter_upwards [pos, bounds] with p hp hb
    rcases hp.eq_or_lt with h | h
    · simp [← h]
    · exact mul_le_mul_of_nonneg_right (hb h).2 hp
-- END READER smoothScale_average

-- BEGIN READER smoothScale_dilation
theorem smoothScale_dilation (k J N D : ℝ) (hJ : 0 < J) :
    k * J * N / (J * D) = k * (N / D) := by
  rw [mul_assoc, mul_div_assoc, mul_div_mul_left _ _ hJ.ne']
-- END READER smoothScale_dilation

-- BEGIN READER smoothScale_chord
theorem smoothScale_chord (l b : ℝ) (hb : 0 < b)
    (midpoint : 99 / 100 * l ^ 2 / 8 ≤ b ^ 2 / 2) :
    l < 3 * b := by
  by_contra! h
  nlinarith [mul_self_le_mul_self (show 0 ≤ 3 * b by linarith) h]
-- END READER smoothScale_chord

-- BEGIN READER smoothScale_derivative
theorem smoothScale_derivative {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set ℝ} {t : ℝ} (hs : s ∈ 𝓝 t) (q : α → ℝ) (W V : ℝ → α → ℝ)
    (B : α → ℝ) (hq : AEStronglyMeasurable q μ)
    (hw : ∀ᶠ x in 𝓝 t, AEStronglyMeasurable (W x) μ)
    (hv : AEStronglyMeasurable (V t) μ)
    (hD : Integrable (W t) μ) (hN : Integrable (fun p => q p * W t p) μ)
    (hB : Integrable B μ) (hBq : Integrable (fun p => ‖q p‖ * B p) μ)
    (bound : ∀ᵐ p ∂μ, ∀ x ∈ s, ‖V x p‖ ≤ B p)
    (diff : ∀ᵐ p ∂μ, ∀ x ∈ s, HasDerivAt (fun y => W y p) (V x p) x)
    (mass : 0 < ∫ p, W t p ∂μ) :
    HasDerivAt (fun x => (∫ p, q p * W x p ∂μ) / (∫ p, W x p ∂μ))
      (((∫ p, q p * V t p ∂μ) * (∫ p, W t p ∂μ) -
        (∫ p, q p * W t p ∂μ) * (∫ p, V t p ∂μ)) / (∫ p, W t p ∂μ) ^ 2) t := by
  have den := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hw hD hv bound hB diff).2
  have num := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x p => q p * W x p) (F' := fun x p => q p * V x p)
    hs (hw.mono fun x hx => hq.mul hx) hN (hq.mul hv)
    (bound.mono fun p hp x hx => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hp x hx) (norm_nonneg _)) hBq
    (diff.mono fun p hp x hx => (hp x hx).const_mul (q p))).2
  exact num.div den mass.ne'
-- END READER smoothScale_derivative

-- BEGIN READER smoothScale_second
theorem smoothScale_second (D N I J IJ m mi mj DiJ : ℝ) (mass : 0 < D)
    (rule : N = IJ * D + mi * J + mj * I + m * DiJ) :
    IJ = (N - m * DiJ - mi * J - mj * I) / D := by
  rw [eq_div_iff mass.ne']
  linarith
-- END READER smoothScale_second

-- BEGIN READER smoothScale_first_bound
theorem smoothScale_first_bound (D U A B : ℝ) (mass : 0 < D) (bound : |A| ≤ B)
    (rule : U * D = A) : |U| ≤ B / D := by
  rw [le_div_iff₀ mass, ← abs_of_pos mass, ← abs_mul, rule]
  exact bound
-- END READER smoothScale_first_bound

-- BEGIN READER smoothScale_edge_support
theorem smoothScale_edge_support (q d : ℝ) (near : d ≤ 1 / 64 + q / 64)
    (scale : |q - 1| ≤ d) :
    d ≤ 2 / 63 ∧ 7 / 8 ≤ q ∧ q ≤ 9 / 8 := by
  obtain ⟨hl, hu⟩ := abs_le.mp scale
  constructor
  · linarith
  · constructor <;> linarith
-- END READER smoothScale_edge_support

-- BEGIN READER smoothScale_time_fraction
theorem smoothScale_time_fraction (a b h : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : 0 ≤ h) (small : h ≤ 1) :
    h * min 1 (a + b) ≤ min a h + min b h ∧
    min a (1 / 64) + min b (1 / 64) ≤ min 1 (a + b) := by
  have top : h * min 1 (a + b) ≤ h :=
    mul_le_of_le_one_right hh (min_le_left _ _)
  constructor
  · rcases le_total h a with big | short
    · rw [min_eq_right big]
      exact top.trans (le_add_of_nonneg_right (le_min hb hh))
    rcases le_total h b with big | short'
    · rw [min_eq_right big]
      exact top.trans (le_add_of_nonneg_left (le_min ha hh))
    rw [min_eq_left short, min_eq_left short']
    exact (mul_le_of_le_one_left (le_min zero_le_one (add_nonneg ha hb)) small).trans
      (min_le_right _ _)
  · refine le_min ?_ (add_le_add (min_le_left _ _) (min_le_left _ _))
    linarith [min_le_right a (1 / 64), min_le_right b (1 / 64)]
-- END READER smoothScale_time_fraction

-- BEGIN READER smoothScale_edge_derivative
theorem smoothScale_edge_derivative (D U A B c L : ℝ)
    (pos : 0 < L) (hc : 0 < c) (mass : c * L ≤ D)
    (bound : |A| ≤ B * L) (rule : U * D = A) :
    |U| ≤ B / c := by
  have hd : 0 < D := (mul_pos hc pos).trans_le mass
  apply (le_div_iff₀ hc).mpr
  apply le_of_mul_le_mul_right _ pos
  rw [mul_assoc]
  have h := mul_le_mul_of_nonneg_left mass (abs_nonneg U)
  rw [← abs_of_pos hd, ← abs_mul, rule] at h
  exact h.trans bound
-- END READER smoothScale_edge_derivative

-- BEGIN READER smoothScale_plane_window
theorem smoothScale_plane_window (u T z : ℝ) (h : |T - u| ≤ z * u)
    (hz : 0 ≤ z) (small : z < 1) :
    T / (1 + z) ≤ u ∧ u ≤ T / (1 - z) := by
  obtain ⟨lo, hi⟩ := abs_le.mp h
  rw [div_le_iff₀ (by linarith : 0 < 1 + z), le_div_iff₀ (by linarith : 0 < 1 - z)]
  constructor <;> linarith
-- END READER smoothScale_plane_window

-- BEGIN READER smoothScale_plane_moments
theorem smoothScale_plane_moments (w : ℝ → ℝ) (T : ℝ) (hT : 0 < T)
    (mass : 0 < ∫ y : ℝ, y * w y) :
    (∫ u : ℝ, Real.sqrt u * u * w (u / T)) / (∫ u : ℝ, u * w (u / T)) =
      Real.sqrt T * ((∫ y : ℝ, Real.sqrt y * y * w y) / (∫ y : ℝ, y * w y)) := by
  have change (f : ℝ → ℝ) : (∫ u : ℝ, f u) = T * ∫ y : ℝ, f (T * y) := by
    rw [Measure.integral_comp_mul_left f T, abs_of_pos (inv_pos.mpr hT), smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
  have den : (∫ u : ℝ, u * w (u / T)) = T ^ 2 * ∫ y : ℝ, y * w y := by
    rw [change, pow_two, mul_assoc, ← integral_const_mul T (fun y => y * w y)]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun y => by simp only [mul_div_cancel_left₀ _ hT.ne', mul_assoc]
  have num : (∫ u : ℝ, Real.sqrt u * u * w (u / T)) =
      Real.sqrt T * T ^ 2 * ∫ y : ℝ, Real.sqrt y * y * w y := by
    rw [change, show Real.sqrt T * T ^ 2 = T * (Real.sqrt T * T) by ring,
      mul_assoc, ← integral_const_mul (Real.sqrt T * T)]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      simp only [Real.sqrt_mul hT.le, mul_div_cancel_left₀ _ hT.ne']
      ring
  rw [num, den]
  field_simp
-- END READER smoothScale_plane_moments

-- BEGIN READER smoothScale_mass
theorem smoothScale_mass {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : Set α} (meas : MeasurableSet A) (fin : μ A ≠ ⊤) (w : α → ℝ)
    (hw : Integrable w μ) (nonneg : ∀ p, 0 ≤ w p) (core : ∀ p ∈ A, w p = 1) :
    μ.real A ≤ ∫ p, w p ∂μ := by
  rw [← integral_indicator_one meas]
  apply integral_mono ((integrable_indicator_iff meas).mpr
    (integrableOn_const fin)) hw
  intro p
  by_cases h : p ∈ A
  · rw [Set.indicator_of_mem h, core p h]
    exact le_rfl
  · simpa [h] using nonneg p
-- END READER smoothScale_mass

-- BEGIN READER smoothScale_limit
theorem smoothScale_limit {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (N D : ℕ → α → ℝ) (f g B : α → ℝ) (hB : Integrable B μ)
    (mn : ∀ i, AEStronglyMeasurable (N i) μ) (md : ∀ i, AEStronglyMeasurable (D i) μ)
    (bn : ∀ i, ∀ᵐ y ∂μ, ‖N i y‖ ≤ B y) (bd : ∀ i, ∀ᵐ y ∂μ, ‖D i y‖ ≤ B y)
    (hn : ∀ᵐ y ∂μ, Tendsto (fun i => N i y) atTop (𝓝 (f y)))
    (hd : ∀ᵐ y ∂μ, Tendsto (fun i => D i y) atTop (𝓝 (g y)))
    (pos : 0 < ∫ y, g y ∂μ) :
    Tendsto (fun i => (∫ y, N i y ∂μ) / (∫ y, D i y ∂μ)) atTop
      (𝓝 ((∫ y, f y ∂μ) / (∫ y, g y ∂μ))) := by
  exact (tendsto_integral_of_dominated_convergence B mn hB bn hn).div
    (tendsto_integral_of_dominated_convergence B md hB bd hd) pos.ne'
-- END READER smoothScale_limit

-- BEGIN READER smoothScale_crossing
theorem smoothScale_crossing (t s d R : ℝ) (past : s < t) (space : 0 ≤ d)
    (large : max d (Real.sqrt (t - s)) < R) :
    d < R ∧ ∃ u, t - R ^ 2 < u ∧ u < s := by
  rcases max_lt_iff.mp large with ⟨hd, hr⟩
  refine ⟨hd, exists_between ?_⟩
  have h := Real.sq_sqrt (sub_nonneg.mpr past.le)
  nlinarith [Real.sqrt_nonneg (t - s), space.trans_lt hd]
-- END READER smoothScale_crossing

-- BEGIN READER smoothScale_reweight
theorem smoothScale_reweight (μ : Measure ℝ) (a : ℝ) (ha : 0 ≤ a)
    (center : ∫ y, (Real.sqrt y - a) ∂μ = 0)
    (hm : Integrable (fun y => Real.sqrt y - a) μ)
    (hY : Integrable (fun y => y) μ)
    (hZ : Integrable (fun y => Real.sqrt y * y) μ)
    (positive : 0 < ∫ y, y ∂μ)
    (support : ∀ᵐ y ∂μ, 0 ≤ y) (varies : 0 < μ {y | Real.sqrt y ≠ a}) :
    a < (∫ y, Real.sqrt y * y ∂μ) / (∫ y, y ∂μ) := by
  let f := fun y : ℝ => Real.sqrt y * y - a * y - a ^ 2 * (Real.sqrt y - a)
  have hi : Integrable f μ := (hZ.sub (hY.const_mul a)).sub (hm.const_mul (a ^ 2))
  have factor (y : ℝ) (hy : 0 ≤ y) :
      f y = (Real.sqrt y - a) ^ 2 * (Real.sqrt y + a) := by
    dsimp [f]
    linear_combination (a - Real.sqrt y) * Real.sq_sqrt hy
  have pos : 0 < ∫ y, f y ∂μ := by
    apply (integral_pos_iff_support_of_nonneg_ae _ hi).mpr
    · apply varies.trans_le
      apply measure_mono_ae
      filter_upwards [support] with y hy h
      change Real.sqrt y ≠ a at h
      change f y ≠ 0
      rw [factor y hy]
      exact (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
        (by have := Real.sqrt_nonneg y; grind)).ne'
    · filter_upwards [support] with y hy
      change 0 ≤ f y
      rw [factor y hy]
      exact mul_nonneg (sq_nonneg _) (add_nonneg (Real.sqrt_nonneg _) ha)
  change 0 < ∫ y, Real.sqrt y * y - a * y - a ^ 2 * (Real.sqrt y - a) ∂μ at pos
  have subInt : Integrable (fun y => Real.sqrt y * y - a * y) μ := hZ.sub (hY.const_mul a)
  rw [integral_sub subInt (hm.const_mul (a ^ 2)),
    integral_sub hZ (hY.const_mul a), integral_const_mul, integral_const_mul, center,
    mul_zero, sub_zero] at pos
  exact (lt_div_iff₀ positive).mpr (sub_pos.mp pos)
-- END READER smoothScale_reweight


-- BEGIN READER smoothScale_plane_speed
theorem smoothScale_plane_speed (a T : ℝ) (ha : 0 < a) (hT : 0 < T) :
    HasDerivAt (fun t => a * Real.sqrt t) (a / (2 * Real.sqrt T)) T ∧
    0 < a / (2 * Real.sqrt T) := by
  refine ⟨?_, div_pos ha (mul_pos two_pos (Real.sqrt_pos.mpr hT))⟩
  simpa only [mul_one_div] using ((hasDerivAt_id' T).sqrt hT.ne').const_mul a
-- END READER smoothScale_plane_speed

-- BEGIN READER smoothScale_plane_log
theorem smoothScale_plane_log (a T : ℝ) (ha : 0 < a) (hT : 0 < T) :
    HasDerivAt (fun t => Real.log (a * Real.sqrt t)) (1 / (2 * T)) T := by
  have ht := Real.sqrt_pos.mpr hT
  have step := (smoothScale_plane_speed a T ha hT).1.log (mul_pos ha ht).ne'
  convert step using 1
  field_simp
  nlinarith [Real.sq_sqrt hT.le]
-- END READER smoothScale_plane_log

-- BEGIN READER smoothScale_plane_gain
theorem smoothScale_plane_gain (m mt lap g : ℕ → ℝ) (a b : ℝ)
    (hm : Tendsto m atTop (𝓝 a)) (ht : Tendsto mt atTop (𝓝 b))
    (hl : Tendsto lap atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 0))
    (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ j in atTop, 0 < (mt j - lap j) / m j + g j ^ 2 / m j ^ 2 := by
  have step := ((ht.sub hl).div hm ha.ne').add
    ((hg.pow 2).div (hm.pow 2) (pow_ne_zero _ ha.ne'))
  exact step.eventually (lt_mem_nhds (by simpa using div_pos hb ha))
-- END READER smoothScale_plane_gain

end RicciFlow.MeanCurvature
