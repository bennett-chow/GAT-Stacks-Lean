/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.Compact

/-! # A smooth step cutoff and the mass sandwich

Elementary real and measure helpers for the dimension-`n` row-slice tail
(`RowSliceGenSmallTailProof`):

* `exists_smoothStep_cutoff`: for `s > 0` a smooth `χ : ℝ → ℝ` with values in `[0, 1]`,
  `χ = 1` on `(-∞, s]`, `χ = 0` on `(2s, ∞)`, and bounded first and second derivatives;
* `measureReal_le_integral_smoothStep`: `μ{Q ≤ s} ≤ ∫ χ(Q) dμ ≤ μ{Q ≤ 2s}`;
* `tendsto_zero_of_forall_small_eventually_le`: a nonnegative sequence eventually below every
  small `e` tends to zero;
* `abs_mul_sub_mul_le_chain`: `|a(D - L) - bN| ≤ c(|D| + |L| + N)` for `|a|, |b| ≤ c`, `N ≥ 0`.
-/

set_option autoImplicit false

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace RicciFlow.Analysis

/-- A continuous function vanishing off a compact interval is bounded. -/
theorem exists_abs_le_of_continuous_vanishing_off_Icc {f : ℝ → ℝ} (hf : Continuous f)
    {l r : ℝ} (hlr : l ≤ r) (h0 : ∀ x, x ∉ Icc l r → f x = 0) :
    ∃ c, 0 ≤ c ∧ ∀ x, |f x| ≤ c := by
  obtain ⟨c, hc⟩ :=
    (isCompact_Icc (a := l) (b := r)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨c, (norm_nonneg _).trans (hc l ⟨le_rfl, hlr⟩), fun x => ?_⟩
  by_cases hx : x ∈ Icc l r
  · exact hc x hx
  · rw [h0 x hx, abs_zero]
    exact (norm_nonneg _).trans (hc l ⟨le_rfl, hlr⟩)

/-- **The smooth step cutoff.** For `s > 0` there is a smooth `χ` with values in `[0, 1]`,
`χ = 1` on `(-∞, s]`, `χ = 0` on `(2s, ∞)`, and `|χ'|, |χ''| ≤ c`. -/
theorem exists_smoothStep_cutoff {s : ℝ} (hs : 0 < s) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, x ≤ s → χ x = 1) ∧ (∀ x, 2 * s < x → χ x = 0) ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      ∃ c, 0 ≤ c ∧ (∀ x, |deriv χ x| ≤ c) ∧ (∀ x, |deriv (deriv χ) x| ≤ c) := by
  set χ : ℝ → ℝ := fun x => Real.smoothTransition ((2 * s - x) / s) with hχdef
  have hχ : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp
      ((contDiff_const.sub contDiff_id).div_const s)
  have h1 : ∀ x, x ≤ s → χ x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hs]; linarith)
  have h0 : ∀ x, 2 * s < x → χ x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le)
  have hloc : ∀ x, x ∉ Icc s (2 * s) → χ =ᶠ[𝓝 x] fun _ => χ x := by
    intro x hx
    rcases not_and_or.mp hx with hx | hx
    · have hx' : x < s := not_le.mp hx
      filter_upwards [Iio_mem_nhds hx'] with z hz
      rw [h1 z (le_of_lt hz), h1 x hx'.le]
    · have hx' : 2 * s < x := not_le.mp hx
      filter_upwards [Ioi_mem_nhds hx'] with z hz
      rw [h0 z hz, h0 x hx']
  have hd1 : ∀ x, x ∉ Icc s (2 * s) → deriv χ x = 0 := fun x hx => by
    rw [(hloc x hx).deriv_eq, deriv_const]
  have hd2 : ∀ x, x ∉ Icc s (2 * s) → deriv (deriv χ) x = 0 := by
    intro x hx
    have hopen : IsOpen (Icc s (2 * s))ᶜ := isClosed_Icc.isOpen_compl
    have hev : deriv χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hx] with z hz
      exact hd1 z hz
    rw [hev.deriv_eq, deriv_const]
  have hc1 : Continuous (deriv χ) := hχ.continuous_deriv (by simp)
  have hc2 : Continuous (deriv (deriv χ)) := (hχ.iterate_deriv 2).continuous
  obtain ⟨c₁, hc₁0, hc₁⟩ := exists_abs_le_of_continuous_vanishing_off_Icc hc1 (by linarith) hd1
  obtain ⟨c₂, hc₂0, hc₂⟩ := exists_abs_le_of_continuous_vanishing_off_Icc hc2 (by linarith) hd2
  refine ⟨χ, hχ, h1, h0, fun x => ⟨Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩, max c₁ c₂, le_max_of_le_left hc₁0,
    fun x => (hc₁ x).trans (le_max_left _ _), fun x => (hc₂ x).trans (le_max_right _ _)⟩

/-- **Cutoff sandwich.** If `1_{x ≤ s} ≤ χ ≤ 1_{x ≤ 2s}` pointwise, then
`μ{Q ≤ s} ≤ ∫ χ(Q) dμ ≤ μ{Q ≤ 2s}` (as real measures). -/
theorem measureReal_le_integral_smoothStep {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {Q : α → ℝ} (hQ : Measurable Q) {χ : ℝ → ℝ} {s : ℝ}
    (h1 : ∀ x, x ≤ s → χ x = 1) (h0 : ∀ x, 2 * s < x → χ x = 0)
    (h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hint : Integrable (fun x => χ (Q x)) μ) :
    μ.real {x | Q x ≤ s} ≤ ∫ x, χ (Q x) ∂μ ∧ ∫ x, χ (Q x) ∂μ ≤ μ.real {x | Q x ≤ 2 * s} := by
  have hm1 : MeasurableSet {x | Q x ≤ s} := measurableSet_le hQ measurable_const
  have hm2 : MeasurableSet {x | Q x ≤ 2 * s} := measurableSet_le hQ measurable_const
  constructor
  · rw [← integral_indicator_one hm1]
    refine integral_mono ((integrable_const 1).indicator hm1) hint fun x => ?_
    by_cases hx : Q x ≤ s
    · rw [indicator_of_mem (show x ∈ {x | Q x ≤ s} from hx), h1 _ hx]; rfl
    · rw [indicator_of_notMem (show x ∉ {x | Q x ≤ s} from hx)]
      exact (h01 _).1
  · rw [← integral_indicator_one hm2]
    refine integral_mono hint ((integrable_const 1).indicator hm2) fun x => ?_
    by_cases hx : Q x ≤ 2 * s
    · rw [indicator_of_mem (show x ∈ {x | Q x ≤ 2 * s} from hx)]
      exact (h01 _).2
    · rw [indicator_of_notMem (show x ∉ {x | Q x ≤ 2 * s} from hx), h0 _ (not_le.mp hx)]

/-- A nonnegative sequence that is eventually below every small `e` tends to zero. -/
theorem tendsto_zero_of_forall_small_eventually_le {F : ℕ → ℝ} (h0 : ∀ i, 0 ≤ F i)
    (h : ∀ e : ℝ, 0 < e → e ≤ 1 / 2 → ∀ᶠ i in atTop, F i ≤ e) :
    Tendsto F atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le (h0 i),
    fun a ha => ?_⟩
  have hm : 0 < min (a / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  filter_upwards [h _ hm (min_le_right _ _)] with i hi
  linarith [min_le_left (a / 2) (1 / 2 : ℝ)]

/-- The real algebra of a chain-rule bound: `|a(D - L) - bN| ≤ c(|D| + |L| + N)`. -/
theorem abs_mul_sub_mul_le_chain {a b D L N c : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ c)
    (hN : 0 ≤ N) : |a * (D - L) - b * N| ≤ c * (|D| + |L| + N) := by
  have h1 := norm_sub_le (a * (D - L)) (b * N)
  have h2 := norm_sub_le D L
  simp only [Real.norm_eq_abs] at h1 h2
  have hc : 0 ≤ c := (abs_nonneg _).trans ha
  calc |a * (D - L) - b * N| ≤ |a * (D - L)| + |b * N| := h1
    _ = |a| * |D - L| + |b| * N := by rw [abs_mul, abs_mul, abs_of_nonneg hN]
    _ ≤ c * (|D| + |L|) + c * N :=
        add_le_add (mul_le_mul ha h2 (abs_nonneg _) hc) (mul_le_mul_of_nonneg_right hb hN)
    _ = c * (|D| + |L| + N) := by ring

/-- `2√H ≤ H/b + b` for `H ≥ 0`, `b > 0`. -/
theorem two_mul_sqrt_le_div_add {H b : ℝ} (hH : 0 ≤ H) (hb : 0 < b) :
    2 * Real.sqrt H ≤ H / b + b := by
  have hs := Real.sq_sqrt hH
  have hsq := sq_nonneg (Real.sqrt H - b)
  rw [div_add' _ _ _ hb.ne', le_div_iff₀ hb]
  nlinarith

/-- `√c √H ≤ c H / (4 b) + b` for `c, H ≥ 0`, `b > 0`. -/
theorem sqrt_mul_sqrt_le_mul_div_add {c H b : ℝ} (hc : 0 ≤ c) (hH : 0 ≤ H) (hb : 0 < b) :
    Real.sqrt c * Real.sqrt H ≤ c * H / (4 * b) + b := by
  have h3 : (Real.sqrt c * Real.sqrt H) ^ 2 = c * H := by
    rw [mul_pow, Real.sq_sqrt hc, Real.sq_sqrt hH]
  rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt c * Real.sqrt H - 2 * b)]

/-- `|y| P ≤ P / b + b y² P` for `P ≥ 0`, `b > 0`. -/
theorem abs_mul_le_div_add_mul_sq_of_nonneg {y P b : ℝ} (hP : 0 ≤ P) (hb : 0 < b) :
    |y| * P ≤ P / b + b * (y ^ 2 * P) := by
  have hy : |y| ≤ 1 / b + b * y ^ 2 := by
    have h1 := sq_nonneg (b * |y| - 1)
    have h2 : (b * |y| - 1) ^ 2 = b ^ 2 * y ^ 2 - 2 * (b * |y|) + 1 := by
      rw [← sq_abs y]; ring
    have h3 : 0 ≤ b * |y| := mul_nonneg hb.le (abs_nonneg y)
    rw [div_add' _ _ _ hb.ne', le_div_iff₀ hb]
    nlinarith
  calc |y| * P ≤ (1 / b + b * y ^ 2) * P := mul_le_mul_of_nonneg_right hy hP
    _ = P / b + b * (y ^ 2 * P) := by ring

end RicciFlow.Analysis
