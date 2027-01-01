/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Antitone functions from a nonpositive distributional derivative

A function `F` continuous on `[a, b]` whose distributional derivative on `(a, b)` is
nonpositive, in the sense `∫ ψ' F ≥ 0` for every smooth compactly supported `ψ ≥ 0` with support
in `(a, b)`, is antitone on `[a, b]`. Mathlib's `antitoneOn_of_deriv_nonpos` needs
differentiability of `F`; here `F` is only continuous.

The proof tests against the smooth ramps `ψ(r) = R((r - s)/ε) R((t - r)/ε)`, `R` Mathlib's
`Real.smoothTransition`: for `s + ε ≤ t - ε` the derivative splits as `ψ' = R₁' + R₂'` with
`R₁' ≥ 0` of mass `1` near `s` and `R₂' ≤ 0` of mass `-1` near `t`, so
`0 ≤ ∫ ψ' F ≲ F(s) - F(t)` as `ε → 0`. The endpoints follow by continuity.

This is step 4 of lane L1 of the scout report S-PAIR (the pairing monotonicity for chart-Lipschitz
viscosity heat subsolutions).

## Results

* `antitoneOn_of_integral_deriv_mul_nonneg`: the statement above.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff

noncomputable section

namespace RicciFlow.Analysis.AntitoneOfIntegralDeriv

/-- The increasing ramp `r ↦ R((r - s)/ε)`, `0` for `r ≤ s` and `1` for `r ≥ s + ε`. -/
private def upRamp (s ε r : ℝ) : ℝ := Real.smoothTransition ((r - s) / ε)

/-- The decreasing ramp `r ↦ R((t - r)/ε)`, `1` for `r ≤ t - ε` and `0` for `r ≥ t`. -/
private def downRamp (t ε r : ℝ) : ℝ := Real.smoothTransition ((t - r) / ε)

/-- The increasing ramp is smooth. -/
private theorem contDiff_upRamp (s ε : ℝ) : ContDiff ℝ ∞ (upRamp s ε) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ε)

/-- The decreasing ramp is smooth. -/
private theorem contDiff_downRamp (t ε : ℝ) : ContDiff ℝ ∞ (downRamp t ε) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const ε)

/-- The derivative of the increasing ramp. -/
private theorem hasDerivAt_upRamp (s ε r : ℝ) :
    HasDerivAt (upRamp s ε) (deriv Real.smoothTransition ((r - s) / ε) * (1 / ε)) r := by
  have h1 : HasDerivAt (fun r : ℝ => (r - s) / ε) (1 / ε) r :=
    ((hasDerivAt_id' r).sub_const s).div_const ε
  exact ((Real.smoothTransition.contDiffAt (n := 1)).differentiableAt (by norm_num)).hasDerivAt.comp
    r h1

/-- The derivative of the decreasing ramp. -/
private theorem hasDerivAt_downRamp (t ε r : ℝ) :
    HasDerivAt (downRamp t ε) (deriv Real.smoothTransition ((t - r) / ε) * (-1 / ε)) r := by
  have h1 : HasDerivAt (fun r : ℝ => (t - r) / ε) (-1 / ε) r :=
    ((hasDerivAt_id' r).const_sub t).div_const ε
  exact ((Real.smoothTransition.contDiffAt (n := 1)).differentiableAt (by norm_num)).hasDerivAt.comp
    r h1

/-- The increasing ramp vanishes to the left of `s`. -/
private theorem upRamp_eq_zero {s ε r : ℝ} (hε : 0 < ε) (hr : r ≤ s) : upRamp s ε r = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)

/-- The increasing ramp equals `1` to the right of `s + ε`. -/
private theorem upRamp_eq_one {s ε r : ℝ} (hε : 0 < ε) (hr : s + ε ≤ r) : upRamp s ε r = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hε).2 (by linarith))

/-- The decreasing ramp vanishes to the right of `t`. -/
private theorem downRamp_eq_zero {t ε r : ℝ} (hε : 0 < ε) (hr : t ≤ r) : downRamp t ε r = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)

/-- The decreasing ramp equals `1` to the left of `t - ε`. -/
private theorem downRamp_eq_one {t ε r : ℝ} (hε : 0 < ε) (hr : r ≤ t - ε) :
    downRamp t ε r = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hε).2 (by linarith))

/-- The derivative of the increasing ramp vanishes off `[s, s + ε]`. -/
private theorem deriv_upRamp_eq_zero {s ε r : ℝ} (hε : 0 < ε) (hr : r ∉ Icc s (s + ε)) :
    deriv (upRamp s ε) r = 0 := by
  rcases not_and_or.1 hr with hr | hr
  · have h : upRamp s ε =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds (not_le.1 hr)] with x hx using upRamp_eq_zero hε hx.le
    rw [h.deriv_eq, deriv_const]
  · have h : upRamp s ε =ᶠ[𝓝 r] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (not_le.1 hr)] with x hx using upRamp_eq_one hε hx.le
    rw [h.deriv_eq, deriv_const]

/-- The derivative of the decreasing ramp vanishes off `[t - ε, t]`. -/
private theorem deriv_downRamp_eq_zero {t ε r : ℝ} (hε : 0 < ε) (hr : r ∉ Icc (t - ε) t) :
    deriv (downRamp t ε) r = 0 := by
  rcases not_and_or.1 hr with hr | hr
  · have h : downRamp t ε =ᶠ[𝓝 r] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds (not_le.1 hr)] with x hx using downRamp_eq_one hε hx.le
    rw [h.deriv_eq, deriv_const]
  · have h : downRamp t ε =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (not_le.1 hr)] with x hx using downRamp_eq_zero hε hx.le
    rw [h.deriv_eq, deriv_const]

/-- The derivative of the increasing ramp is nonnegative. -/
private theorem deriv_upRamp_nonneg {s ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    0 ≤ deriv (upRamp s ε) r := by
  rw [(hasDerivAt_upRamp s ε r).deriv]
  exact mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by positivity)

/-- The derivative of the decreasing ramp is nonpositive. -/
private theorem deriv_downRamp_nonpos {t ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    deriv (downRamp t ε) r ≤ 0 := by
  rw [(hasDerivAt_downRamp t ε r).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos Real.smoothTransition.monotone.deriv_nonneg
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) hε.le)

/-- A continuous function with compact support in `[c, d]` is integrable. -/
private theorem integrable_of_support_Icc {f : ℝ → ℝ} {c d : ℝ} (hf : ContinuousOn f (Icc c d))
    (hz : ∀ r ∉ Icc c d, f r = 0) : Integrable f :=
  (hf.integrableOn_compact isCompact_Icc).integrable_of_forall_notMem_eq_zero hz

/-- The total mass of the derivative of the increasing ramp is `1`. -/
private theorem integral_deriv_upRamp {s ε : ℝ} (hε : 0 < ε) :
    ∫ r, deriv (upRamp s ε) r = 1 := by
  have hc : Continuous (deriv (upRamp s ε)) := (contDiff_upRamp s ε).continuous_deriv (by simp)
  have hi : Integrable (deriv (upRamp s ε)) :=
    integrable_of_support_Icc hc.continuousOn fun r hr => deriv_upRamp_eq_zero hε hr
  have hbot : Tendsto (upRamp s ε) atBot (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_le_atBot s] with r hr using (upRamp_eq_zero hε hr).symm)
  have htop : Tendsto (upRamp s ε) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (s + ε)] with r hr using (upRamp_eq_one hε hr).symm)
  rw [integral_of_hasDerivAt_of_tendsto (fun r => ((contDiff_upRamp s ε).differentiable
    (by simp) r).hasDerivAt) hi hbot htop, sub_zero]

/-- The total mass of the derivative of the decreasing ramp is `-1`. -/
private theorem integral_deriv_downRamp {t ε : ℝ} (hε : 0 < ε) :
    ∫ r, deriv (downRamp t ε) r = -1 := by
  have hc : Continuous (deriv (downRamp t ε)) :=
    (contDiff_downRamp t ε).continuous_deriv (by simp)
  have hi : Integrable (deriv (downRamp t ε)) :=
    integrable_of_support_Icc hc.continuousOn fun r hr => deriv_downRamp_eq_zero hε hr
  have hbot : Tendsto (downRamp t ε) atBot (𝓝 1) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_le_atBot (t - ε)] with r hr using (downRamp_eq_one hε hr).symm)
  have htop : Tendsto (downRamp t ε) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop t] with r hr using (downRamp_eq_zero hε hr).symm)
  rw [integral_of_hasDerivAt_of_tendsto (fun r => ((contDiff_downRamp t ε).differentiable
    (by simp) r).hasDerivAt) hi hbot htop, zero_sub]

/-- **The interior case.** For `a < s < t < b`, the hypothesis gives `F t ≤ F s`. -/
private theorem le_of_integral_deriv_mul_nonneg {F : ℝ → ℝ} {a b : ℝ}
    (hF : ContinuousOn F (Icc a b))
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo a b →
      (∀ t, 0 ≤ ψ t) → 0 ≤ ∫ t, deriv ψ t * F t)
    {s t : ℝ} (has : a < s) (hst : s < t) (htb : t < b) : F t ≤ F s := by
  refine le_of_forall_pos_lt_add fun η hη => ?_
  have hsI : Icc a b ∈ 𝓝 s := Icc_mem_nhds has (hst.trans htb)
  have htI : Icc a b ∈ 𝓝 t := Icc_mem_nhds (has.trans hst) htb
  obtain ⟨δ₁, hδ₁, hs⟩ := Metric.continuousAt_iff.1 (hF.continuousAt hsI) (η / 3)
    (by positivity)
  obtain ⟨δ₂, hδ₂, ht⟩ := Metric.continuousAt_iff.1 (hF.continuousAt htI) (η / 3)
    (by positivity)
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min (min δ₁ δ₂) ((t - s) / 2) / 2 := ⟨_, rfl⟩
  have hm : 0 < min (min δ₁ δ₂) ((t - s) / 2) :=
    lt_min (lt_min hδ₁ hδ₂) (by linarith)
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hε₁ : ε < δ₁ := by
    have := min_le_left (min δ₁ δ₂) ((t - s) / 2)
    have := min_le_left δ₁ δ₂
    linarith
  have hε₂ : ε < δ₂ := by
    have := min_le_left (min δ₁ δ₂) ((t - s) / 2)
    have := min_le_right δ₁ δ₂
    linarith
  have hεst : s + ε ≤ t - ε := by
    have := min_le_right (min δ₁ δ₂) ((t - s) / 2)
    linarith
  have hR₁ := contDiff_upRamp s ε
  have hR₂ := contDiff_downRamp t ε
  -- the test function and its derivative
  have hderiv (r : ℝ) : deriv (fun x => upRamp s ε x * downRamp t ε x) r =
      deriv (upRamp s ε) r + deriv (downRamp t ε) r := by
    rw [deriv_fun_mul (hR₁.differentiable (by simp) r) (hR₂.differentiable (by simp) r)]
    have h1 : deriv (upRamp s ε) r * downRamp t ε r = deriv (upRamp s ε) r := by
      by_cases hr : r ∈ Icc s (s + ε)
      · rw [downRamp_eq_one hε (hr.2.trans hεst), mul_one]
      · rw [deriv_upRamp_eq_zero hε hr, zero_mul]
    have h2 : upRamp s ε r * deriv (downRamp t ε) r = deriv (downRamp t ε) r := by
      by_cases hr : r ∈ Icc (t - ε) t
      · rw [upRamp_eq_one hε (hεst.trans hr.1), one_mul]
      · rw [deriv_downRamp_eq_zero hε hr, mul_zero]
    rw [h1, h2]
  have hsupp (r : ℝ) (hr : r ∉ Icc s t) : upRamp s ε r * downRamp t ε r = 0 := by
    rcases not_and_or.1 hr with hr | hr
    · rw [upRamp_eq_zero hε (not_le.1 hr).le, zero_mul]
    · rw [downRamp_eq_zero hε (not_le.1 hr).le, mul_zero]
  have hψc : HasCompactSupport (fun x => upRamp s ε x * downRamp t ε x) :=
    HasCompactSupport.intro isCompact_Icc hsupp
  have hψs : tsupport (fun x => upRamp s ε x * downRamp t ε x) ⊆ Ioo a b := by
    refine (closure_minimal (fun r hr => ?_) isClosed_Icc).trans (Icc_subset_Ioo has htb)
    by_contra hr'
    exact hr (hsupp r hr')
  have hψ0 (r : ℝ) : 0 ≤ upRamp s ε r * downRamp t ε r :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hmain := h (fun x => upRamp s ε x * downRamp t ε x) (hR₁.mul hR₂) hψc hψs hψ0
  simp only [hderiv, add_mul] at hmain
  -- integrability
  have hFs : ContinuousOn F (Icc s (s + ε)) :=
    hF.mono (Icc_subset_Icc has.le (by linarith))
  have hFt : ContinuousOn F (Icc (t - ε) t) :=
    hF.mono (Icc_subset_Icc (by linarith) htb.le)
  have hc₁ : Continuous (deriv (upRamp s ε)) := hR₁.continuous_deriv (by simp)
  have hc₂ : Continuous (deriv (downRamp t ε)) := hR₂.continuous_deriv (by simp)
  have hd₁ : Integrable (deriv (upRamp s ε)) :=
    integrable_of_support_Icc hc₁.continuousOn fun r hr => deriv_upRamp_eq_zero hε hr
  have hd₂ : Integrable (deriv (downRamp t ε)) :=
    integrable_of_support_Icc hc₂.continuousOn fun r hr => deriv_downRamp_eq_zero hε hr
  have hi₁ : Integrable fun r => deriv (upRamp s ε) r * F r :=
    integrable_of_support_Icc (hc₁.continuousOn.mul hFs) fun r hr => by
      rw [deriv_upRamp_eq_zero hε hr, zero_mul]
  have hi₂ : Integrable fun r => deriv (downRamp t ε) r * F r :=
    integrable_of_support_Icc (hc₂.continuousOn.mul hFt) fun r hr => by
      rw [deriv_downRamp_eq_zero hε hr, zero_mul]
  rw [integral_add hi₁ hi₂] at hmain
  -- the two bounds
  have hb₁ : ∫ r, deriv (upRamp s ε) r * F r ≤ F s + η / 3 := by
    calc ∫ r, deriv (upRamp s ε) r * F r ≤ ∫ r, deriv (upRamp s ε) r * (F s + η / 3) := by
          refine integral_mono hi₁ (hd₁.mul_const _) fun r => ?_
          by_cases hr : r ∈ Icc s (s + ε)
          · refine mul_le_mul_of_nonneg_left ?_ (deriv_upRamp_nonneg hε r)
            have hd : dist r s < δ₁ := by
              rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]
              linarith [hr.2]
            have := hs hd
            rw [Real.dist_eq] at this
            linarith [le_abs_self (F r - F s)]
          · simp only [deriv_upRamp_eq_zero hε hr, zero_mul, le_refl]
      _ = F s + η / 3 := by rw [integral_mul_const, integral_deriv_upRamp hε, one_mul]
  have hb₂ : ∫ r, deriv (downRamp t ε) r * F r ≤ -(F t - η / 3) := by
    calc ∫ r, deriv (downRamp t ε) r * F r ≤ ∫ r, deriv (downRamp t ε) r * (F t - η / 3) := by
          refine integral_mono hi₂ (hd₂.mul_const _) fun r => ?_
          by_cases hr : r ∈ Icc (t - ε) t
          · refine mul_le_mul_of_nonpos_left ?_ (deriv_downRamp_nonpos hε r)
            have hd : dist r t < δ₂ := by
              rw [Real.dist_eq, abs_of_nonpos (by linarith [hr.2])]
              linarith [hr.1]
            have := ht hd
            rw [Real.dist_eq] at this
            linarith [neg_abs_le (F r - F t)]
          · simp only [deriv_downRamp_eq_zero hε hr, zero_mul, le_refl]
      _ = -(F t - η / 3) := by rw [integral_mul_const, integral_deriv_downRamp hε]; ring
  linarith

/-- **Antitone from a nonpositive distributional derivative.** Let `F` be continuous on
`[a, b]` and suppose `∫ ψ'(t) F(t) dt ≥ 0` for every smooth `ψ ≥ 0` with compact support in
`(a, b)`. Then `F` is antitone on `[a, b]`. -/
theorem antitoneOn_of_integral_deriv_mul_nonneg {F : ℝ → ℝ} {a b : ℝ}
    (hF : ContinuousOn F (Icc a b))
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo a b →
      (∀ t, 0 ≤ ψ t) → 0 ≤ ∫ t, deriv ψ t * F t) :
    AntitoneOn F (Icc a b) := by
  intro s hs t ht hst
  rcases hst.lt_or_eq with hst | rfl
  swap
  · exact le_rfl
  set m := (s + t) / 2 with hm
  have hsm : s < m := by linarith
  have hmt : m < t := by linarith
  -- first `t' → t` from the left, then `s' → s` from the right
  have hstep (s' : ℝ) (hs' : s' ∈ Ioo s m) : F t ≤ F s' := by
    have hlim : Tendsto F (𝓝[Ioo m t] t) (𝓝 (F t)) :=
      ((hF t ht).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc
        (hs.1.trans hsm.le) ht.2))).tendsto
    have hne : (𝓝[Ioo m t] t).NeBot := right_nhdsWithin_Ioo_neBot hmt
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t' ht'
    exact le_of_integral_deriv_mul_nonneg hF h (hs.1.trans_lt hs'.1) (hs'.2.trans ht'.1)
      (ht'.2.trans_le ht.2)
  have hlim : Tendsto F (𝓝[Ioo s m] s) (𝓝 (F s)) :=
    ((hF s hs).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc hs.1
      (hmt.le.trans ht.2)))).tendsto
  have hne : (𝓝[Ioo s m] s).NeBot := left_nhdsWithin_Ioo_neBot hsm
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with s' hs' using hstep s' hs'

end RicciFlow.Analysis.AntitoneOfIntegralDeriv
