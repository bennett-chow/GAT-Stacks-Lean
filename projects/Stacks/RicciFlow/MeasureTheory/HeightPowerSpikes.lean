/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Spikes, small sets and the passage from measure to mean square

Source: DG Stacks, geometric measure theory, chapter 12 §6, page `height-power`
("Higher integrability of the height"), sections `#spike`, `#tail`, `#upgrade` and `#product`.

The page bounds the normalized height `w = z / E` of a varifold in `L^{2q}` with
`q = m / (m - 1)` (that varifold estimate is **not proved here**) and then uses the bound
through a few elementary steps. This file proves those steps.

* **The spike (`#spike`).** For an integer `k ≥ 1` let `u_k = √k` on `[0, 1/k]` and `0`
  elsewhere (`spike`). For every real `s > 0`, `∫₀¹ |u_k|^s = (√k)^s / k = k^{s/2 - 1}`
  (`integral_abs_spike_rpow`). So `∫₀¹ u_k² = 1` for all `k` (`integral_spike_sq`), while
  `∫₀¹ |u_k| = 1/√k → 0` (`integral_abs_spike`, `tendsto_integral_abs_spike`), the support
  has length `1/k` (`volume_support_spike`), and for `s > 2` the integrals tend to `+∞`
  (`tendsto_integral_abs_spike_rpow_atTop`).
* **Exponents (`#product`).** For real `1 < m < p`, with `q = m/(m-1)` and `p' = p/(p-1)`:
  `1/q + 1/m = 1`, `1/p' = 1 - 1/p`, `1 - 1/m < 1 - 1/p`, hence `p' < q`, and `q ≤ 2q`
  (`conjugate_exponents`).
* **Hölder over a small set (`#tail`).** For a nonnegative `g` in `L^q(μ)` and a measurable
  `F` of finite measure, `∫_F g dμ ≤ (∫ g^q dμ)^{1/q} μ(F)^{1/m}` (`setIntegral_le_small_set`).
  With `g = |w|²` this is the page's `∫_F |w|² ≤ ‖|w|²‖_q μ(F)^{1/m}`.
* **Pointwise split (`#upgrade`).** If `‖v‖ ≤ K` then `‖w - v‖² ≤ 2‖w‖² + 2K²`
  (`sq_norm_sub_le_of_norm_le`); hence at every point
  `‖w - v‖² ≤ ε² + 1_F (2‖w‖² + 2K²)` with `F = {ε < ‖w - v‖}` (`pointwise_split`).
* **Two limits (`#upgrade`).** If `a_j ≥ 0` and for every `ε > 0` there is a sequence
  `b_j → 0` with `a_j ≤ M ε² + 2C b_j^{1/m} + 2K² b_j` for all `j` (here `m > 0`), then
  `a_j → 0` (`tendsto_of_two_limits`). On the page `a_j = ∫_{D_j} |w_j - v_j|² dμ_j` and
  `b_j = μ_j(F_j)`. Integrating the pointwise split against `μ_j` to obtain that bound uses
  the varifold estimate and is **not proved here**.

The spike is also the contrast for the two-limit step: with `v_j = 0` and `w_j = u_j` the
threshold sets have length `1/j → 0`, but `∫ |w_j - v_j|² = 1` for every `j`.
-/

namespace RicciFlow.MeasureTheory.HeightPowerSpikes

open Filter Topology _root_.MeasureTheory

/-- The spike `u_k` on the real line: the constant `√k` on the interval `[0, 1/k]` and `0`
elsewhere. For `k ≥ 1` the interval lies in `[0, 1]`. (For `k = 0` Lean's `1 / 0 = 0` makes
this the function `0`, since `√0 = 0`.) -/
noncomputable def spike (k : ℕ) : ℝ → ℝ :=
  Set.indicator (Set.Icc 0 (1 / (k : ℝ))) (fun _ => Real.sqrt k)

/-- The integral over `[0, 1]` of a constant `c` times the indicator of `[0, a]`, for
`0 ≤ a ≤ 1`, is `a c`. -/
theorem intervalIntegral_indicator_Icc {a c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (∫ x in (0 : ℝ)..1, (Set.Icc 0 a).indicator (fun _ => c) x) = a * c := by
  rw [intervalIntegral.integral_congr (g := {x : ℝ | x ≤ a}.indicator (fun _ => c)) ?_,
    intervalIntegral.integral_indicator ⟨ha0, ha1⟩, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero]
  intro x hx
  rw [Set.uIcc_of_le zero_le_one] at hx
  by_cases hxa : x ≤ a
  · rw [Set.indicator_of_mem (show x ∈ Set.Icc 0 a from ⟨hx.1, hxa⟩),
      Set.indicator_of_mem (show x ∈ {x : ℝ | x ≤ a} from hxa)]
  · rw [Set.indicator_of_notMem (show x ∉ Set.Icc 0 a from fun h => hxa h.2),
      Set.indicator_of_notMem (show x ∉ {x : ℝ | x ≤ a} from hxa)]

/-- For `s > 0` the power `|u_k|^s` is the constant `(√k)^s` on `[0, 1/k]` and `0` elsewhere;
`s > 0` gives `0^s = 0` off the interval. -/
theorem abs_spike_rpow (k : ℕ) {s : ℝ} (hs : 0 < s) :
    (fun x => |spike k x| ^ s) =
      (Set.Icc 0 (1 / (k : ℝ))).indicator (fun _ => Real.sqrt k ^ s) := by
  funext x
  unfold spike
  by_cases hx : x ∈ Set.Icc 0 (1 / (k : ℝ))
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, abs_of_nonneg (Real.sqrt_nonneg _)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, abs_zero,
      Real.zero_rpow hs.ne']

/-- **The spike integrals.** For an integer `k ≥ 1` and a real `s > 0`,
`∫₀¹ |u_k|^s = (√k)^s · (1/k) = k^{s/2 - 1}` (real powers). The hypothesis `k ≥ 1` puts
`[0, 1/k]` inside `[0, 1]`; `s > 0` makes the integrand vanish off the support. -/
theorem integral_abs_spike_rpow {k : ℕ} (hk : 0 < k) {s : ℝ} (hs : 0 < s) :
    (∫ x in (0 : ℝ)..1, |spike k x| ^ s) = (k : ℝ) ^ (s / 2 - 1) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1 : 1 / (k : ℝ) ≤ 1 := by
    rw [div_le_one hk0]
    exact Nat.one_le_cast.mpr hk
  rw [abs_spike_rpow k hs, intervalIntegral_indicator_Icc (by positivity) hk1,
    Real.rpow_sub_one hk0.ne', Real.rpow_div_two_eq_sqrt _ hk0.le]
  ring

/-- **The square of a spike has integral one:** `∫₀¹ u_k² = 1` for every integer `k ≥ 1`
(the case `s = 2` of `integral_abs_spike_rpow`). -/
theorem integral_spike_sq {k : ℕ} (hk : 0 < k) :
    (∫ x in (0 : ℝ)..1, spike k x ^ 2) = 1 := by
  have h := integral_abs_spike_rpow hk (by norm_num : (0 : ℝ) < 2)
  have h2 : ∀ x, |spike k x| ^ (2 : ℝ) = spike k x ^ 2 := fun x => by
    rw [Real.rpow_two, sq_abs]
  simp only [h2] at h
  rw [h]
  norm_num

/-- **The spike has small mean:** `∫₀¹ |u_k| = 1/√k` for every integer `k ≥ 1` (the case
`s = 1` of `integral_abs_spike_rpow`, using `k^{-1/2} = √k / k = 1/√k`). -/
theorem integral_abs_spike {k : ℕ} (hk : 0 < k) :
    (∫ x in (0 : ℝ)..1, |spike k x|) = 1 / Real.sqrt k := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsq : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk0).ne'
  have h := integral_abs_spike_rpow hk one_pos
  simp only [Real.rpow_one] at h
  rw [h, Real.rpow_sub_one hk0.ne', ← Real.sqrt_eq_rpow, eq_div_iff hsq, div_mul_eq_mul_div,
    Real.mul_self_sqrt hk0.le, div_self hk0.ne']

/-- **The mean of the spike tends to zero:** `∫₀¹ |u_k| → 0` as `k → ∞`. -/
theorem tendsto_integral_abs_spike :
    Tendsto (fun k : ℕ => ∫ x in (0 : ℝ)..1, |spike k x|) atTop (𝓝 0) := by
  refine (tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [integral_abs_spike hk, one_div]
  rfl

/-- **Higher powers of the spike blow up:** for every real `s > 2`,
`∫₀¹ |u_k|^s = k^{s/2 - 1} → +∞` as `k → ∞`, since `s/2 - 1 > 0`. -/
theorem tendsto_integral_abs_spike_rpow_atTop {s : ℝ} (hs : 2 < s) :
    Tendsto (fun k : ℕ => ∫ x in (0 : ℝ)..1, |spike k x| ^ s) atTop atTop := by
  refine ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < s / 2 - 1)).comp
    tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (integral_abs_spike_rpow hk (by linarith)).symm

/-- **The support of the spike shrinks:** for `k ≥ 1` the set where `u_k ≠ 0` is `[0, 1/k]`,
of Lebesgue measure `1/k`. -/
theorem volume_support_spike {k : ℕ} (hk : 0 < k) :
    volume (Function.support (spike k)) = ENNReal.ofReal (1 / (k : ℝ)) := by
  have hsq : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)).ne'
  unfold spike
  rw [Set.support_indicator, Function.support_const hsq, Set.inter_univ,
    Real.volume_Icc, sub_zero]

/-- **The exponents of the page.** For real `1 < m < p`, with `q = m/(m-1)` (the Hölder
conjugate of `m`) and `p' = p/(p-1)` (the conjugate of `p`):
`1/q + 1/m = 1`, `1/p' = 1 - 1/p`, `1 - 1/m < 1 - 1/p` (this is where `p > m` is used),
`p' < q`, and `q ≤ 2q`. -/
theorem conjugate_exponents {m p : ℝ} (hm : 1 < m) (hmp : m < p) :
    1 / (m / (m - 1)) + 1 / m = 1 ∧ 1 / (p / (p - 1)) = 1 - 1 / p ∧
      1 - 1 / m < 1 - 1 / p ∧ p / (p - 1) < m / (m - 1) ∧
      m / (m - 1) ≤ 2 * (m / (m - 1)) := by
  have hm0 : 0 < m := by linarith
  have hp0 : 0 < p := by linarith
  have hm1 : 0 < m - 1 := by linarith
  have hp1 : 0 < p - 1 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [one_div_div, ← add_div, sub_add_cancel, div_self hm0.ne']
  · rw [one_div_div, sub_div, div_self hp0.ne']
  · have : 1 / p < 1 / m := one_div_lt_one_div_of_lt hm0 hmp
    linarith
  · rw [div_lt_div_iff₀ hp1 hm1]
    nlinarith
  · have : 0 < m / (m - 1) := div_pos hm0 hm1
    linarith

/-- **Hölder's inequality over a set of small measure.** Let `μ` be a measure, `F` a
measurable set with `μ F < ∞`, `m > 1` and `q = m/(m-1)`. For a nonnegative `g` in `L^q(μ)`,
`∫_F g dμ ≤ (∫ g^q dμ)^{1/q} μ(F)^{1/m}`.

This is Hölder's inequality with the conjugate exponents `q, m` applied to `g` and the
indicator `1_F`, whose `L^m` norm is `μ(F)^{1/m}`; `μ F < ∞` makes `1_F` lie in `L^m`. -/
theorem setIntegral_le_small_set {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : Set α}
    {g : α → ℝ} {m : ℝ} (hm : 1 < m) (hF : MeasurableSet F) (hμF : μ F < ⊤)
    (hg : ∀ x, 0 ≤ g x) (hgq : MemLp g (ENNReal.ofReal (m / (m - 1))) μ) :
    (∫ x in F, g x ∂μ) ≤
      (∫ x, g x ^ (m / (m - 1)) ∂μ) ^ (1 / (m / (m - 1))) * (μ F).toReal ^ (1 / m) := by
  have hq : (m / (m - 1)).HolderConjugate m :=
    ((Real.holderConjugate_iff_eq_conjExponent hm).2 rfl).symm
  have hind : MemLp (F.indicator (fun _ => (1 : ℝ))) (ENNReal.ofReal m) μ :=
    memLp_indicator_const _ hF 1 (Or.inr hμF.ne)
  have key := integral_mul_le_Lp_mul_Lq_of_nonneg hq (Eventually.of_forall hg)
    (Eventually.of_forall fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x) hgq hind
  have hpow : (fun a => F.indicator (fun _ => (1 : ℝ)) a ^ m) = F.indicator (fun _ => 1) := by
    funext x
    by_cases hx : x ∈ F
    · simp [hx]
    · simp [hx, Real.zero_rpow (by linarith : m ≠ 0)]
  have hB : (∫ a, F.indicator (fun _ => (1 : ℝ)) a ^ m ∂μ) = (μ F).toReal := by
    rw [hpow, integral_indicator_const _ hF, smul_eq_mul, mul_one, measureReal_def]
  have hA : (∫ x in F, g x ∂μ) = ∫ a, g a * F.indicator (fun _ => (1 : ℝ)) a ∂μ := by
    rw [← integral_indicator hF]
    congr 1
    funext x
    by_cases hx : x ∈ F
    · simp [hx]
    · simp [hx]
  rw [hB] at key
  rw [hA]
  exact key

/-- **The second half of the pointwise split.** In a seminormed group, if `‖v‖ ≤ K` then
`‖w - v‖² ≤ 2‖w‖² + 2K²`: the triangle inequality gives `‖w - v‖ ≤ ‖w‖ + K`, and
`(a + b)² ≤ 2a² + 2b²`. -/
theorem sq_norm_sub_le_of_norm_le {E : Type*} [SeminormedAddCommGroup E] {w v : E} {K : ℝ}
    (hv : ‖v‖ ≤ K) : ‖w - v‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * K ^ 2 := by
  have h1 : ‖w - v‖ ≤ ‖w‖ + K := (norm_sub_le w v).trans (by linarith)
  have h2 : ‖w - v‖ ^ 2 ≤ (‖w‖ + K) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖w‖ - K)]

/-- **The pointwise split.** Let `w, v` be functions with values in a seminormed group,
with `‖v x‖ ≤ K` everywhere, and let `F = {y : ε < ‖w y - v y‖}` be the threshold set.
At every point, `‖w - v‖² ≤ ε² + 1_F (2‖w‖² + 2K²)`: off `F` the difference is at most `ε`,
and on `F` the bound `‖v‖ ≤ K` gives `‖w - v‖² ≤ 2‖w‖² + 2K²`. -/
theorem pointwise_split {α E : Type*} [SeminormedAddCommGroup E] {w v : α → E} {K ε : ℝ}
    (hv : ∀ x, ‖v x‖ ≤ K) (x : α) :
    ‖w x - v x‖ ^ 2 ≤
      ε ^ 2 + Set.indicator {y | ε < ‖w y - v y‖} (fun y => 2 * ‖w y‖ ^ 2 + 2 * K ^ 2) x := by
  by_cases hx : ε < ‖w x - v x‖
  · rw [Set.indicator_of_mem (show x ∈ {y | ε < ‖w y - v y‖} from hx)]
    have h := sq_norm_sub_le_of_norm_le (w := w x) (hv x)
    nlinarith [sq_nonneg ε]
  · rw [Set.indicator_of_notMem (show x ∉ {y | ε < ‖w y - v y‖} from hx), add_zero]
    exact pow_le_pow_left₀ (norm_nonneg _) (not_lt.mp hx) 2

/-- **The two-limit argument.** Let `a_j ≥ 0` and `m > 0`. Suppose that for every `ε > 0`
there is a sequence `b_j → 0` with `a_j ≤ M ε² + 2C b_j^{1/m} + 2K² b_j` for every `j`.
Then `a_j → 0`.

First fix `ε`: since `1/m > 0`, `b_j^{1/m} → 0`, so `limsup a_j ≤ M ε²`. Then let `ε ↓ 0`.
No sign conditions on `M, C, K` are needed. -/
theorem tendsto_of_two_limits {a : ℕ → ℝ} {M C K m : ℝ} (hm : 0 < m) (ha : ∀ j, 0 ≤ a j)
    (h : ∀ ε > 0, ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧
      ∀ j, a j ≤ M * ε ^ 2 + 2 * C * b j ^ (1 / m) + 2 * K ^ 2 * b j) :
    Tendsto a atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set ε : ℝ := min 1 (δ / (4 * (|M| + 1)))
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ δ / (4 * (|M| + 1)) := min_le_right _ _
  obtain ⟨b, hb, hab⟩ := h ε hε0
  have hb1 : Tendsto (fun j => b j ^ (1 / m)) atTop (𝓝 0) := by
    have h0 := (Real.continuousAt_rpow_const 0 (1 / m) (Or.inr (by positivity))).tendsto.comp hb
    rwa [Real.zero_rpow (by positivity : (1 / m) ≠ 0)] at h0
  have hc := (hb1.const_mul (2 * C)).add (hb.const_mul (2 * K ^ 2))
  rw [mul_zero, mul_zero, add_zero] at hc
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc (δ / 2) (by positivity)
  refine ⟨N, fun j hj => ?_⟩
  have h1 := hN j hj
  rw [Real.dist_eq, sub_zero] at h1 ⊢
  rw [abs_of_nonneg (ha j)]
  have h2 := hab j
  have h4 := (abs_lt.mp h1).2
  have hεsq : ε ^ 2 ≤ ε := by nlinarith
  have hM : M * ε ^ 2 ≤ |M| * ε :=
    (mul_le_mul_of_nonneg_right (le_abs_self M) (sq_nonneg ε)).trans
      (mul_le_mul_of_nonneg_left hεsq (abs_nonneg M))
  have hMε : |M| * (δ / (4 * (|M| + 1))) ≤ δ / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [abs_nonneg M]
  have hMε' : |M| * ε ≤ |M| * (δ / (4 * (|M| + 1))) :=
    mul_le_mul_of_nonneg_left hε2 (abs_nonneg M)
  linarith

end RicciFlow.MeasureTheory.HeightPowerSpikes
