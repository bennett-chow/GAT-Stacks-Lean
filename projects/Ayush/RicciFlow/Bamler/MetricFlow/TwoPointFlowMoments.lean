/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.TwoPointFlow
import RicciFlow.Bamler.MetricFlow.Concentration
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Variance, concentration and moments of the two-point flow

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Example 3.50
(arXiv 2008.09298v2: the unlabelled example after `Ex_not_Hausdorff`).

The source computes, for `p > 0` and `s ≤ t`,
`∫∫ d_s^p dν_{±D/2,t;s} dν_{±D/2,t;s} = (D^p/2)(1 - e^{-C(t-s)/D²})`, concludes
`Var(ν_{±D/2,t;s}) ≤ (C/2)(t - s)` and that `X_{C,D}` is `C/2`-concentrated. With the printed
kernel the off-diagonal mass of an independent pair from one row is `2 p (1 - p) =
(1 - e^{-2C(t-s)/D²})/2`, so the exponent carries a factor `2`:

* `TwoPointFlow.moment_kernel`: `∫∫ d^p = (D^p/2)(1 - e^{-2C(t-s)/D²})`;
* `MetricFlow.twoPoint_variance_kernel_self`: `Var(ν_{x;s}) = (D²/2)(1 - e^{-2C(t-s)/D²})`;
* `MetricFlow.twoPoint_variance_kernel_swap`: `Var(ν_{x;s}, ν_{x';s}) = (D²/2)(1 + e^{-2C(t-s)/D²})`
  for the two different points `x ≠ x'`;
* `MetricFlow.twoPoint_isHConcentrated_of_le`: `X_{C,D}` is `H`-concentrated for every `H ≥ C`,
  over any time set;
* `MetricFlow.twoPoint_univ_isHConcentrated_iff_le`: over `ℝ` it is `H`-concentrated exactly when
  `H ≥ C`. In particular the printed `C/2`-concentration fails
  (`MetricFlow.twoPoint_univ_not_isHConcentrated_half`). The qualitative conclusion of the
  example, an `H`-concentrated metric flow without Gaussian concentration, holds with `H = C`.

For the moment bound the printed right side `C' (t - s)^p` is not scale invariant: under parabolic
rescaling `d^p` scales like `(t - s)^{p/2}`, and the Gaussian concentration bound on super Ricci
flows is `∫∫ d^p ≤ C_p (t - s)^{p/2}`. `MetricFlow.twoPoint_univ_not_moment_le` shows that every
bound `∫∫ d^p ≤ C' (t - s)^q` with `q > 1` fails over `ℝ`; with `q = p/2` this is the statement
for `p > 2` (`MetricFlow.twoPoint_univ_not_moment_le_half`), and with the printed `q = p` it
already fails for `p > 1`. Conversely `MetricFlow.twoPoint_moment_le` proves
`∫∫ d^p ≤ C^{p/2} (t - s)^{p/2}` for `0 < p ≤ 2`, so `p = 2` is the exact threshold.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Bamler.TwoPointFlow

variable {C D τ : ℝ}

/-- Lebesgue integration against a backward row. -/
theorem lintegral_kernel (x : Slice D) (f : Slice D → ℝ≥0∞) :
    ∫⁻ y, f y ∂kernel C D τ x =
      ENNReal.ofReal (weight C D τ) * f x + ENNReal.ofReal (1 - weight C D τ) * f (swap x) := by
  rw [kernel_apply, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul]

private theorem exp_two_mul (C D τ : ℝ) :
    Real.exp (-(2 * C * τ) / D ^ 2) = Real.exp (-(C * τ) / D ^ 2) ^ 2 := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The `p`-th moment of an independent pair from one backward row, for `p > 0`. -/
theorem moment_kernel (hD : 0 < D) (hC : 0 ≤ C) (hτ : 0 ≤ τ) {p : ℝ} (hp : 0 < p)
    (x : Slice D) :
    ∫⁻ y₁, ∫⁻ y₂, edist y₁ y₂ ^ p ∂kernel C D τ x ∂kernel C D τ x =
      ENNReal.ofReal (D ^ p / 2 * (1 - Real.exp (-(2 * C * τ) / D ^ 2))) := by
  have hw0 := (weight_pos C D τ).le
  have hw1 : 0 ≤ 1 - weight C D τ := by linarith [weight_le_one (D := D) hC hτ]
  simp only [lintegral_kernel, edist_self, ENNReal.zero_rpow_of_pos hp, mul_zero, add_zero,
    zero_add, edist_swap hD, edist_comm (swap x) x]
  rw [ENNReal.ofReal_rpow_of_nonneg hD.le hp.le, ← ENNReal.ofReal_mul hw1,
    ← ENNReal.ofReal_mul hw0, ← ENNReal.ofReal_mul hw0, ← ENNReal.ofReal_mul hw1,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [exp_two_mul, weight]
  ring

/-- The metric variance of one backward row. -/
theorem variance_kernel_self (hD : 0 < D) (hC : 0 ≤ C) (hτ : 0 ≤ τ) (x : Slice D) :
    metricVariance (kernel C D τ x) (kernel C D τ x) =
      ENNReal.ofReal (D ^ 2 / 2 * (1 - Real.exp (-(2 * C * τ) / D ^ 2))) := by
  have h := moment_kernel hD hC hτ (p := 2) two_pos x
  simp only [ENNReal.rpow_two, Real.rpow_two] at h
  exact h

/-- The metric variance of the rows of the two different points. -/
theorem variance_kernel_swap (hD : 0 < D) (hC : 0 ≤ C) (hτ : 0 ≤ τ) (x : Slice D) :
    metricVariance (kernel C D τ x) (kernel C D τ (swap x)) =
      ENNReal.ofReal (D ^ 2 / 2 * (1 + Real.exp (-(2 * C * τ) / D ^ 2))) := by
  have hw0 := (weight_pos C D τ).le
  have hw1 : 0 ≤ 1 - weight C D τ := by linarith [weight_le_one (D := D) hC hτ]
  simp only [metricVariance, lintegral_kernel, edist_self, mul_zero, add_zero, zero_add,
    swap_swap, edist_swap hD, edist_comm (swap x) x, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  rw [← ENNReal.ofReal_pow hD.le, ← ENNReal.ofReal_mul hw0, ← ENNReal.ofReal_mul hw0,
    ← ENNReal.ofReal_mul hw1, ← ENNReal.ofReal_mul hw1,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [exp_two_mul, weight]
  ring

/-- `z - z² ≤ 1 - e^{-z}` for `|z| ≤ 1`. -/
private theorem sub_sq_le_one_sub_exp_neg {z : ℝ} (hz : |z| ≤ 1) :
    z - z ^ 2 ≤ 1 - Real.exp (-z) := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := -z) (by rwa [abs_neg])
  rw [abs_le] at h
  nlinarith [h.2]

/-- The self-variance of a row is at most `C τ`. -/
theorem variance_le (hD : 0 < D) :
    D ^ 2 / 2 * (1 - Real.exp (-(2 * C * τ) / D ^ 2)) ≤ C * τ := by
  have h : 1 - Real.exp (-(2 * C * τ / D ^ 2)) ≤ 2 * C * τ / D ^ 2 := by
    linarith [Real.one_sub_le_exp_neg (2 * C * τ / D ^ 2)]
  rw [← neg_div] at h
  have hD2 : 0 < D ^ 2 := by positivity
  calc D ^ 2 / 2 * (1 - Real.exp (-(2 * C * τ) / D ^ 2)) ≤ D ^ 2 / 2 * (2 * C * τ / D ^ 2) := by
        gcongr
    _ = C * τ := by field_simp

/-- If the self-variance bound `≤ H τ` holds for all `τ > 0`, then `C ≤ H`. -/
theorem le_of_variance_le (hD : 0 < D) (hC : 0 < C) {H : ℝ} (hH : 0 ≤ H)
    (h : ∀ τ : ℝ, 0 < τ → D ^ 2 / 2 * (1 - Real.exp (-(2 * C * τ) / D ^ 2)) ≤ H * τ) :
    C ≤ H := by
  by_contra hlt
  push Not at hlt
  have hD2 : 0 < D ^ 2 := by positivity
  set τ : ℝ := (C - H) * D ^ 2 / (4 * C ^ 2) with hτ
  have hτ0 : 0 < τ := by
    have : 0 < C - H := by linarith
    positivity
  set z : ℝ := 2 * C * τ / D ^ 2 with hz
  have hzval : z = (C - H) / (2 * C) := by
    rw [hz, hτ]
    field_simp
    ring
  have hz0 : 0 ≤ z := by
    rw [hzval]
    have : 0 ≤ C - H := by linarith
    positivity
  have hz1 : z ≤ 1 := by
    rw [hzval, div_le_one (by positivity)]
    linarith
  have hlow := sub_sq_le_one_sub_exp_neg (z := z) (by rw [abs_of_nonneg hz0]; exact hz1)
  have hup := h τ hτ0
  rw [neg_div, ← hz] at hup
  have hDz : D ^ 2 / 2 * z = C * τ := by rw [hz]; field_simp
  have h1 : C * τ * (1 - z) ≤ H * τ := by
    calc C * τ * (1 - z) = D ^ 2 / 2 * (z - z ^ 2) := by rw [← hDz]; ring
      _ ≤ D ^ 2 / 2 * (1 - Real.exp (-z)) := by gcongr
      _ ≤ H * τ := hup
  have h1z : C * (1 - z) = (C + H) / 2 := by
    rw [hzval]
    field_simp
    ring
  have h2 : (C + H) / 2 * τ ≤ H * τ := by
    calc (C + H) / 2 * τ = C * τ * (1 - z) := by rw [← h1z]; ring
      _ ≤ H * τ := h1
  nlinarith

/-- A moment bound with time exponent `q > 1` fails for small elapsed times. -/
theorem not_moment_le_rpow (hD : 0 < D) (hC : 0 < C) {p q : ℝ} (hq : 1 < q) (C' : ℝ) :
    ¬ ∀ τ : ℝ, 0 < τ → D ^ p / 2 * (1 - Real.exp (-(2 * C * τ) / D ^ 2)) ≤ C' * τ ^ q := by
  intro h
  have hD2 : 0 < D ^ 2 := by positivity
  have hDp : 0 < D ^ p := Real.rpow_pos_of_pos hD p
  set a : ℝ := 2 * C / D ^ 2 with ha
  have ha0 : 0 < a := by positivity
  -- for `0 < τ ≤ 1/(2a)`: `D^p a / 4 ≤ C' τ^(q-1)`
  have hsmall : ∀ τ : ℝ, 0 < τ → τ ≤ 1 / (2 * a) → D ^ p * a / 4 ≤ C' * τ ^ (q - 1) := by
    intro τ hτ hτa
    have hz0 : 0 ≤ a * τ := by positivity
    have hz1 : a * τ ≤ 1 / 2 := by
      rw [le_div_iff₀ (by positivity)] at hτa
      nlinarith
    have hlow := sub_sq_le_one_sub_exp_neg (z := a * τ)
      (by rw [abs_of_nonneg hz0]; linarith)
    have hzz : a * τ / 2 ≤ a * τ - (a * τ) ^ 2 := by nlinarith
    have hup := h τ hτ
    have harg : -(2 * C * τ) / D ^ 2 = -(a * τ) := by rw [ha]; ring
    rw [harg] at hup
    have hτq : τ ^ q = τ * τ ^ (q - 1) := by
      rw [← Real.rpow_one_add' hτ.le (by linarith)]
      ring_nf
    have h1 : D ^ p / 2 * (a * τ / 2) ≤ C' * τ ^ q :=
      (mul_le_mul_of_nonneg_left (hzz.trans hlow) (by positivity)).trans hup
    rw [hτq] at h1
    have h2 : τ * (D ^ p * a / 4) ≤ τ * (C' * τ ^ (q - 1)) := by linarith
    exact le_of_mul_le_mul_left h2 hτ
  -- `C' τ^(q-1) → 0` as `τ → 0⁺`
  have htend : Tendsto (fun τ : ℝ => C' * τ ^ (q - 1)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun τ : ℝ => τ ^ (q - 1)) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (q - 1) (Or.inr (by linarith))).tendsto
      rw [Real.zero_rpow (by linarith)] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa using h1.const_mul C'
  have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), D ^ p * a / 4 ≤ C' * τ ^ (q - 1) := by
    have hmem : Ioo (0 : ℝ) (1 / (2 * a)) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
    filter_upwards [hmem] with τ hτ
    exact hsmall τ hτ.1 hτ.2.le
  have h1 := ge_of_tendsto htend hev
  have h2 : 0 < D ^ p * a / 4 := by positivity
  linarith

/-- For `0 < p ≤ 2` the moment is at most `C^{p/2} τ^{p/2}`. -/
theorem moment_le_rpow (hD : 0 < D) (hC : 0 ≤ C) (hτ : 0 ≤ τ) {p : ℝ} (hp0 : 0 < p)
    (hp2 : p ≤ 2) :
    D ^ p / 2 * (1 - Real.exp (-(2 * C * τ) / D ^ 2)) ≤ C ^ (p / 2) * τ ^ (p / 2) := by
  have hD2 : 0 < D ^ 2 := by positivity
  set r : ℝ := C * τ / D ^ 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hrhs : C ^ (p / 2) * τ ^ (p / 2) = D ^ p * r ^ (p / 2) := by
    rw [← Real.mul_rpow hC hτ, hr, Real.div_rpow (by positivity) hD2.le,
      show (D : ℝ) ^ 2 = D ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hD.le]
    rw [show 2 * (p / 2) = p by ring]
    field_simp
  rw [hrhs]
  have harg : -(2 * C * τ) / D ^ 2 = -(2 * r) := by rw [hr]; ring
  rw [harg]
  have hDp : 0 < D ^ p := Real.rpow_pos_of_pos hD p
  have hkey : (1 - Real.exp (-(2 * r))) / 2 ≤ r ^ (p / 2) := by
    rcases eq_or_lt_of_le hr0 with hr00 | hr00
    · rw [← hr00, mul_zero, neg_zero, Real.exp_zero, Real.zero_rpow (by positivity)]
      norm_num
    rcases le_total r 1 with hr1 | hr1
    · have h1 : 1 - Real.exp (-(2 * r)) ≤ 2 * r := by
        linarith [Real.one_sub_le_exp_neg (2 * r)]
      have h2 : r ≤ r ^ (p / 2) := by
        calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
          _ ≤ r ^ (p / 2) := Real.rpow_le_rpow_of_exponent_ge hr00 hr1 (by linarith)
      linarith
    · have h1 : 1 ≤ r ^ (p / 2) := Real.one_le_rpow hr1 (by positivity)
      have h2 := Real.exp_pos (-(2 * r))
      linarith
  calc D ^ p / 2 * (1 - Real.exp (-(2 * r))) = D ^ p * ((1 - Real.exp (-(2 * r))) / 2) := by
        ring
    _ ≤ D ^ p * r ^ (p / 2) := mul_le_mul_of_nonneg_left hkey hDp.le

end Bamler.TwoPointFlow

namespace Bamler.MetricFlow

open TwoPointFlow

variable {C D : ℝ} {I : Set ℝ} {hC : ConstantCondition C} {hD : 0 < D}

/-- The source's moment computation, with the corrected exponent: for `p > 0` and `s ≤ t`,
`∫∫ d_s^p dν_{x;s} dν_{x;s} = (D^p/2)(1 - e^{-2C(t-s)/D²})`. -/
theorem twoPoint_moment (s t : I) (hst : s ≤ t) (x : TwoPointFlow.Slice D) {p : ℝ}
    (hp : 0 < p) :
    ∫⁻ y₁, ∫⁻ y₂, edist y₁ y₂ ^ p ∂(twoPoint C D hC hD I).kernel s t hst x
        ∂(twoPoint C D hC hD I).kernel s t hst x =
      ENNReal.ofReal (D ^ p / 2 * (1 - Real.exp (-(2 * C * ((t : ℝ) - s)) / D ^ 2))) :=
  TwoPointFlow.moment_kernel hD hC.pos.le (sub_nonneg.mpr hst) hp x

/-- The exact kernel variance `Var(ν_{x;s}) = (D²/2)(1 - e^{-2C(t-s)/D²})`. -/
theorem twoPoint_variance_kernel_self (s t : I) (hst : s ≤ t) (x : TwoPointFlow.Slice D) :
    metricVariance ((twoPoint C D hC hD I).kernel s t hst x)
        ((twoPoint C D hC hD I).kernel s t hst x) =
      ENNReal.ofReal (D ^ 2 / 2 * (1 - Real.exp (-(2 * C * ((t : ℝ) - s)) / D ^ 2))) :=
  TwoPointFlow.variance_kernel_self hD hC.pos.le (sub_nonneg.mpr hst) x

/-- The variance between the rows of the two different points,
`(D²/2)(1 + e^{-2C(t-s)/D²})`. -/
theorem twoPoint_variance_kernel_swap (s t : I) (hst : s ≤ t) (x : TwoPointFlow.Slice D) :
    metricVariance ((twoPoint C D hC hD I).kernel s t hst x)
        ((twoPoint C D hC hD I).kernel s t hst (swap x)) =
      ENNReal.ofReal (D ^ 2 / 2 * (1 + Real.exp (-(2 * C * ((t : ℝ) - s)) / D ^ 2))) :=
  TwoPointFlow.variance_kernel_swap hD hC.pos.le (sub_nonneg.mpr hst) x

/-- `X_{C,D}` over any time set is `H`-concentrated exactly when the self-variance bound
`(D²/2)(1 - e^{-2C(t-s)/D²}) ≤ H (t - s)` holds for all its times `s ≤ t`; the bound for the two
different points always holds. -/
theorem twoPoint_isHConcentrated_iff_variance (H : ℝ≥0) :
    (twoPoint C D hC hD I).IsHConcentrated H ↔ ∀ s t : I, s ≤ t →
      D ^ 2 / 2 * (1 - Real.exp (-(2 * C * ((t : ℝ) - s)) / D ^ 2)) ≤ H * ((t : ℝ) - s) := by
  constructor
  · intro h s t hst
    have hv := h s t hst (plus D) (plus D)
    rw [twoPoint_variance_kernel_self, edist_self, zero_pow two_ne_zero, zero_add] at hv
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg H.coe_nonneg (sub_nonneg.mpr hst))).mp hv
  · intro h s t hst x y
    rcases eq_or_eq_swap x y with hy | hy <;> rw [hy]
    · rw [twoPoint_variance_kernel_self, edist_self, zero_pow two_ne_zero, zero_add]
      exact ENNReal.ofReal_le_ofReal (h s t hst)
    · rw [twoPoint_variance_kernel_swap, edist_swap hD, ← ENNReal.ofReal_pow hD.le]
      refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      have : Real.exp (-(2 * C * ((t : ℝ) - s)) / D ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (mul_nonneg (mul_nonneg two_pos.le hC.pos.le) (sub_nonneg.mpr hst)))
          (sq_nonneg D))
      nlinarith [sq_nonneg D]

/-- `X_{C,D}` over any time set is `H`-concentrated for every `H ≥ C`. -/
theorem twoPoint_isHConcentrated_of_le {H : ℝ≥0} (hH : C ≤ H) :
    (twoPoint C D hC hD I).IsHConcentrated H := by
  refine (twoPoint_isHConcentrated_iff_variance H).mpr fun s t hst => ?_
  exact (TwoPointFlow.variance_le hD).trans
    (mul_le_mul_of_nonneg_right hH (sub_nonneg.mpr hst))

/-- Over `ℝ`, `X_{C,D}` is `H`-concentrated exactly when `C ≤ H`. -/
theorem twoPoint_univ_isHConcentrated_iff_le (H : ℝ≥0) :
    (twoPoint C D hC hD univ).IsHConcentrated H ↔ C ≤ H := by
  refine ⟨fun h => ?_, twoPoint_isHConcentrated_of_le⟩
  refine TwoPointFlow.le_of_variance_le hD hC.pos H.coe_nonneg fun τ hτ => ?_
  have := (twoPoint_isHConcentrated_iff_variance H).mp h ⟨0, trivial⟩ ⟨τ, trivial⟩
    (Subtype.mk_le_mk.mpr hτ.le)
  simpa using this

/-- The source's claim that `X_{C,D}` is `C/2`-concentrated fails over `ℝ`. -/
theorem twoPoint_univ_not_isHConcentrated_half :
    ¬ (twoPoint C D hC hD univ).IsHConcentrated (Real.toNNReal (C / 2)) := by
  rw [twoPoint_univ_isHConcentrated_iff_le, Real.coe_toNNReal _ (by linarith [hC.pos])]
  linarith [hC.pos]

/-- Over `ℝ` no moment bound `∫∫ d^p dν_{x;s} dν_{x;s} ≤ C' (t - s)^q` with `p > 0` and time
exponent `q > 1` holds. With `q = p/2` this is the failure of Gaussian-concentration moment
bounds for `p > 2`; with the printed `q = p` it fails already for `p > 1`. -/
theorem twoPoint_univ_not_moment_le {p q : ℝ} (hp : 0 < p) (hq : 1 < q) (C' : ℝ) :
    ¬ ∀ (s t : (univ : Set ℝ)) (hst : s ≤ t) (x : TwoPointFlow.Slice D),
      ∫⁻ y₁, ∫⁻ y₂, edist y₁ y₂ ^ p ∂(twoPoint C D hC hD univ).kernel s t hst x
          ∂(twoPoint C D hC hD univ).kernel s t hst x ≤
        ENNReal.ofReal (C' * ((t : ℝ) - s) ^ q) := by
  intro h
  refine TwoPointFlow.not_moment_le_rpow (p := p) hD hC.pos hq (max C' 0) fun τ hτ => ?_
  have hb := h ⟨0, trivial⟩ ⟨τ, trivial⟩ (Subtype.mk_le_mk.mpr hτ.le) (plus D)
  rw [twoPoint_moment _ _ _ _ hp] at hb
  simp only [sub_zero] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    (hb.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left C' 0)
      (Real.rpow_nonneg hτ.le q))))

/-- The Gaussian-concentration moment failure of Example 3.50: for `p > 2` and every `C'`, the
bound `∫∫ d^p ≤ C' (t - s)^{p/2}` fails over `ℝ`. -/
theorem twoPoint_univ_not_moment_le_half {p : ℝ} (hp : 2 < p) (C' : ℝ) :
    ¬ ∀ (s t : (univ : Set ℝ)) (hst : s ≤ t) (x : TwoPointFlow.Slice D),
      ∫⁻ y₁, ∫⁻ y₂, edist y₁ y₂ ^ p ∂(twoPoint C D hC hD univ).kernel s t hst x
          ∂(twoPoint C D hC hD univ).kernel s t hst x ≤
        ENNReal.ofReal (C' * ((t : ℝ) - s) ^ (p / 2)) :=
  twoPoint_univ_not_moment_le (by linarith) (by linarith) C'

/-- For `0 < p ≤ 2` the scale-invariant moment bound holds with `C' = C^{p/2}`. -/
theorem twoPoint_moment_le (s t : I) (hst : s ≤ t) (x : TwoPointFlow.Slice D) {p : ℝ}
    (hp0 : 0 < p) (hp2 : p ≤ 2) :
    ∫⁻ y₁, ∫⁻ y₂, edist y₁ y₂ ^ p ∂(twoPoint C D hC hD I).kernel s t hst x
        ∂(twoPoint C D hC hD I).kernel s t hst x ≤
      ENNReal.ofReal (C ^ (p / 2) * ((t : ℝ) - s) ^ (p / 2)) := by
  rw [twoPoint_moment _ _ _ _ hp0]
  exact ENNReal.ofReal_le_ofReal
    (TwoPointFlow.moment_le_rpow hD hC.pos.le (sub_nonneg.mpr hst) hp0 hp2)

end Bamler.MetricFlow
