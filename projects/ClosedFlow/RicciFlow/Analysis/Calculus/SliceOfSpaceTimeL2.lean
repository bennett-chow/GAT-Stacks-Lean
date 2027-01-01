/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Space-time `L²` decay and a uniform Lipschitz bound in time give slice `L²` decay

`RicciFlow.Analysis.tendsto_slice_lintegral_sq_of_spacetime`: let `μ` be an s-finite measure on
`X`, `S ⊆ X` measurable with `μ S < ∞`, and `f_i : ℝ → X → ℝ`. If on the past window
`[t₀ - η, t₀] × S` the functions are eventually Lipschitz in time with one constant `L`
(`|f_i(t, x) - f_i(t₀, x)| ≤ L |t - t₀|`) and `∫_{[t₀ - η, t₀] × S} f_i² d(dt ⊗ μ) → 0`, then
`∫_S f_i(t₀, ·)² dμ → 0`.

Proof: for `t ∈ [t₀ - h, t₀]`, `f(t₀)² ≤ 2 f(t)² + 2 L² h²`; averaging over the window of
length `h` and integrating over `S` (Tonelli) gives
`h ∫_S f_i(t₀)² ≤ 2 ∫∫ f_i² + 2 L² h³ μ(S)`. Choose `h` small, then `i` large.

A uniform bound `|∂_t f_i| ≤ L` on the window gives the Lipschitz hypothesis (mean value
inequality). A future window reduces to this one by `t ↦ -t`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace RicciFlow.Analysis

/-- The pointwise step: `f(t₀)² ≤ 2 f(t)² + 2 L² h²` when `|f(t) - f(t₀)| ≤ L |t - t₀|` and
`|t - t₀| ≤ h`. -/
theorem ofReal_sq_le_two_mul_add {a b L s h : ℝ} (hab : |b - a| ≤ L * |s|) (hs : |s| ≤ h) :
    ENNReal.ofReal (a ^ 2) ≤ 2 * ENNReal.ofReal (b ^ 2) + ENNReal.ofReal (2 * L ^ 2 * h ^ 2) := by
  have h1 : (b - a) ^ 2 ≤ (L * |s|) ^ 2 := by
    rw [← sq_abs (b - a)]
    exact pow_le_pow_left₀ (abs_nonneg _) hab 2
  have h2 : |s| ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hs 2
  have h3 : L ^ 2 * |s| ^ 2 ≤ L ^ 2 * h ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg L)
  have key : a ^ 2 ≤ 2 * b ^ 2 + 2 * L ^ 2 * h ^ 2 := by
    nlinarith [sq_nonneg (a - 2 * b)]
  calc ENNReal.ofReal (a ^ 2) ≤ ENNReal.ofReal (2 * b ^ 2 + 2 * L ^ 2 * h ^ 2) :=
        ENNReal.ofReal_le_ofReal key
    _ = ENNReal.ofReal (2 * b ^ 2) + ENNReal.ofReal (2 * L ^ 2 * h ^ 2) :=
        ENNReal.ofReal_add (by positivity) (by positivity)
    _ = 2 * ENNReal.ofReal (b ^ 2) + ENNReal.ofReal (2 * L ^ 2 * h ^ 2) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]

variable {X : Type*} [MeasurableSpace X]

/-- The averaged estimate at one `i` and one `0 < h ≤ η`:
`h ∫_S f(t₀)² ≤ 2 ∫∫_{[t₀-η, t₀] × S} f² + 2 L² h² · h · μ(S)`. -/
theorem ofReal_mul_slice_le (μ : Measure X) [SFinite μ] {S : Set X} (hSm : MeasurableSet S)
    {t₀ η L h : ℝ} (hh : 0 < h) (hhη : h ≤ η) (f : ℝ → X → ℝ)
    (hmeas : AEMeasurable (fun q : ℝ × X => ENNReal.ofReal (f q.1 q.2 ^ 2))
      (((volume : Measure ℝ).prod μ).restrict (Icc (t₀ - η) t₀ ×ˢ S)))
    (hlip : ∀ t ∈ Icc (t₀ - η) t₀, ∀ x ∈ S, |f t x - f t₀ x| ≤ L * |t - t₀|) :
    ENNReal.ofReal h * ∫⁻ x in S, ENNReal.ofReal (f t₀ x ^ 2) ∂μ ≤
      2 * (∫⁻ q in Icc (t₀ - η) t₀ ×ˢ S, ENNReal.ofReal (f q.1 q.2 ^ 2)
        ∂((volume : Measure ℝ).prod μ)) +
      ENNReal.ofReal (2 * L ^ 2 * h ^ 2) * ENNReal.ofReal h * μ S := by
  set c : ℝ≥0∞ := ENNReal.ofReal (2 * L ^ 2 * h ^ 2) with hc
  set J : Set ℝ := Icc (t₀ - η) t₀ with hJ
  set Jh : Set ℝ := Icc (t₀ - h) t₀ with hJh
  have hJhJ : Jh ⊆ J := Icc_subset_Icc (by linarith) le_rfl
  have hvol : (volume : Measure ℝ) Jh = ENNReal.ofReal h := by
    rw [hJh, Real.volume_Icc]
    congr 1
    ring
  -- the pointwise step, averaged in time
  have hx : ∀ x ∈ S, ENNReal.ofReal (f t₀ x ^ 2) * ENNReal.ofReal h ≤
      2 * (∫⁻ t in J, ENNReal.ofReal (f t x ^ 2)) + c * ENNReal.ofReal h := by
    intro x hxS
    calc ENNReal.ofReal (f t₀ x ^ 2) * ENNReal.ofReal h
        = ∫⁻ _ in Jh, ENNReal.ofReal (f t₀ x ^ 2) := by rw [setLIntegral_const, hvol]
      _ ≤ ∫⁻ t in Jh, (2 * ENNReal.ofReal (f t x ^ 2) + c) := by
          refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
          have htJ : t ∈ J := hJhJ ht
          have hs : |t - t₀| ≤ h := by
            rw [abs_le]
            exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
          exact ofReal_sq_le_two_mul_add (hlip t htJ x hxS) hs
      _ = 2 * (∫⁻ t in Jh, ENNReal.ofReal (f t x ^ 2)) + c * ENNReal.ofReal h := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by norm_num),
            setLIntegral_const, hvol]
      _ ≤ 2 * (∫⁻ t in J, ENNReal.ofReal (f t x ^ 2)) + c * ENNReal.ofReal h := by
          exact add_le_add (mul_le_mul_right (lintegral_mono_set hJhJ) _) le_rfl
  -- Tonelli on the product window
  have hprod : ∫⁻ q in J ×ˢ S, ENNReal.ofReal (f q.1 q.2 ^ 2) ∂((volume : Measure ℝ).prod μ) =
      ∫⁻ x in S, (∫⁻ t in J, ENNReal.ofReal (f t x ^ 2)) ∂μ := by
    rw [← Measure.prod_restrict]
    rw [← Measure.prod_restrict] at hmeas
    exact lintegral_prod_symm _ hmeas
  calc ENNReal.ofReal h * ∫⁻ x in S, ENNReal.ofReal (f t₀ x ^ 2) ∂μ
      = ∫⁻ x in S, ENNReal.ofReal (f t₀ x ^ 2) * ENNReal.ofReal h ∂μ := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
    _ ≤ ∫⁻ x in S, (2 * (∫⁻ t in J, ENNReal.ofReal (f t x ^ 2)) + c * ENNReal.ofReal h) ∂μ :=
        setLIntegral_mono' hSm hx
    _ = 2 * (∫⁻ q in J ×ˢ S, ENNReal.ofReal (f q.1 q.2 ^ 2) ∂((volume : Measure ℝ).prod μ)) +
        c * ENNReal.ofReal h * μ S := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by norm_num),
          setLIntegral_const, hprod]

/-- **Space-time `L²` decay plus a uniform Lipschitz bound in time give slice `L²` decay**
(see the module docstring). -/
theorem tendsto_slice_lintegral_sq_of_spacetime (μ : Measure X) [SFinite μ] {S : Set X}
    (hSm : MeasurableSet S) (hS : μ S ≠ ⊤) {t₀ η L : ℝ} (hη : 0 < η) (f : ℕ → ℝ → X → ℝ)
    (hmeas : ∀ᶠ i in atTop, AEMeasurable (fun q : ℝ × X => ENNReal.ofReal (f i q.1 q.2 ^ 2))
      (((volume : Measure ℝ).prod μ).restrict (Icc (t₀ - η) t₀ ×ˢ S)))
    (hlip : ∀ᶠ i in atTop, ∀ t ∈ Icc (t₀ - η) t₀, ∀ x ∈ S,
      |f i t x - f i t₀ x| ≤ L * |t - t₀|)
    (hL2 : Tendsto (fun i => ∫⁻ q in Icc (t₀ - η) t₀ ×ˢ S, ENNReal.ofReal (f i q.1 q.2 ^ 2)
      ∂((volume : Measure ℝ).prod μ)) atTop (𝓝 0)) :
    Tendsto (fun i => ∫⁻ x in S, ENNReal.ofReal (f i t₀ x ^ 2) ∂μ) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, -, hr0, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr0
  set m : ℝ := (μ S).toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hμS : μ S = ENNReal.ofReal m := (ENNReal.ofReal_toReal hS).symm
  set h : ℝ := min (min η 1) (r / (4 * (L ^ 2 + 1) * (m + 1))) with hhdef
  have hh : 0 < h := lt_min (lt_min hη one_pos) (by positivity)
  have hhη : h ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hh1 : h ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hhr : h ≤ r / (4 * (L ^ 2 + 1) * (m + 1)) := min_le_right _ _
  -- the error term is at most `h · r / 2`
  have herr : ENNReal.ofReal (2 * L ^ 2 * h ^ 2) * ENNReal.ofReal h * μ S ≤
      ENNReal.ofReal h * ENNReal.ofReal (r / 2) := by
    rw [hμS, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * L ^ 2 * h ^ 2),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * L ^ 2 * h ^ 2 * h),
      ← ENNReal.ofReal_mul hh.le]
    apply ENNReal.ofReal_le_ofReal
    have hk : 0 < 4 * (L ^ 2 + 1) * (m + 1) := by positivity
    have h4 : h * (4 * (L ^ 2 + 1) * (m + 1)) ≤ r := (le_div_iff₀ hk).1 hhr
    have hL : L ^ 2 * m ≤ (L ^ 2 + 1) * (m + 1) := by nlinarith [sq_nonneg L]
    have hh2 : h ^ 2 ≤ h := by nlinarith
    have : 2 * L ^ 2 * h ^ 2 * m ≤ r / 2 := by
      have e1 : 2 * L ^ 2 * h ^ 2 * m ≤ 2 * h * (L ^ 2 * m) := by
        have := mul_le_mul_of_nonneg_right hh2 (by positivity : 0 ≤ 2 * (L ^ 2 * m))
        nlinarith
      have e2 : 2 * h * (L ^ 2 * m) ≤ 2 * h * ((L ^ 2 + 1) * (m + 1)) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
      nlinarith
    calc 2 * L ^ 2 * h ^ 2 * h * m = h * (2 * L ^ 2 * h ^ 2 * m) := by ring
      _ ≤ h * (r / 2) := mul_le_mul_of_nonneg_left this hh.le
  -- the main term is eventually at most `h · r / 2`
  have hpos : 0 < ENNReal.ofReal h * ENNReal.ofReal (r / 2) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.2 hh).ne' (ENNReal.ofReal_pos.2 (half_pos hr)).ne'
  have h2L2 : Tendsto (fun i => 2 * (∫⁻ q in Icc (t₀ - η) t₀ ×ˢ S,
      ENNReal.ofReal (f i q.1 q.2 ^ 2) ∂((volume : Measure ℝ).prod μ))) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul hL2 (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
    rwa [mul_zero] at this
  have hev := (tendsto_order.1 h2L2).2 _ hpos
  filter_upwards [hmeas, hlip, hev] with i hmi hli hevi
  have hmain := ofReal_mul_slice_le μ hSm hh hhη (f i) hmi hli
  have hsum : ENNReal.ofReal h * ∫⁻ x in S, ENNReal.ofReal (f i t₀ x ^ 2) ∂μ ≤
      ENNReal.ofReal h * ENNReal.ofReal r := by
    calc _ ≤ _ := hmain
      _ ≤ ENNReal.ofReal h * ENNReal.ofReal (r / 2) +
          ENNReal.ofReal h * ENNReal.ofReal (r / 2) := add_le_add hevi.le herr
      _ = ENNReal.ofReal h * ENNReal.ofReal r := by
          rw [← mul_add, ← ENNReal.ofReal_add (half_pos hr).le (half_pos hr).le, add_halves]
  have hcancel := (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hh).ne'
    ENNReal.ofReal_ne_top).1 hsum
  exact hcancel.trans hrε.le

end RicciFlow.Analysis
