/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.PeriodicMaximum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Periodic comparison with time-integrated reaction and forcing

The maximum hypothesis is imposed only at positive spatial maxima. A continuously
differentiable squared positive part reduces this to the existing periodic maximum
principle. Rates need only be continuous on the given closed time interval. The
result includes both endpoints, arbitrary positive period, degenerate diffusion,
and unrestricted drift, with no period-dependent constant.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace RicciFlow.Analysis.Parabolic

private def positiveSquare (x : ℝ) : ℝ := (max 0 x) ^ 2

private theorem hasDerivAt_positiveSquare (x : ℝ) :
    HasDerivAt positiveSquare (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hd := hasDerivAt_const (x := x) (c := (0 : ℝ))
    have heq : positiveSquare =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hx] with y hy
      simp [positiveSquare, max_eq_left hy.le]
    simpa only [max_eq_left hx.le, mul_zero] using hd.congr_of_eventuallyEq heq
  · have hl : HasDerivWithinAt positiveSquare 0 (Iio 0) 0 := by
      apply (hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ))).hasDerivWithinAt.congr
      · intro y hy
        change y < 0 at hy
        simp [positiveSquare, max_eq_left hy.le]
      · simp [positiveSquare]
    have hr : HasDerivWithinAt positiveSquare 0 (Ioi 0) 0 := by
      have hd : HasDerivAt (fun y : ℝ => y ^ 2) 0 0 := by
        simpa using! (hasDerivAt_id (0 : ℝ)).fun_pow 2
      apply hd.hasDerivWithinAt.congr
      · intro y hy
        change 0 < y at hy
        simp [positiveSquare, max_eq_right hy.le]
      · simp [positiveSquare]
    simp only [max_self, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_left_right]
    exact ⟨by simpa using hasDerivWithinAt_iff_tendsto_slope.mp hl,
      by simpa using hasDerivWithinAt_iff_tendsto_slope.mp hr⟩
  · have hd : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using! (hasDerivAt_id x).fun_pow 2
    have heq : positiveSquare =ᶠ[𝓝 x] fun y => y ^ 2 := by
      filter_upwards [lt_mem_nhds hx] with y hy
      simp [positiveSquare, max_eq_right hy.le]
    simpa only [max_eq_right hx.le] using hd.congr_of_eventuallyEq heq

private theorem continuous_positiveSquare : Continuous positiveSquare :=
  (continuous_const.sup continuous_id).pow 2

private theorem localMax_of_positiveSquare {f : ℝ → ℝ} {x : ℝ}
    (hmax : IsLocalMax (fun y => positiveSquare (f y)) x) (hx : 0 < f x) :
    IsLocalMax f x := by
  filter_upwards [hmax] with y hy
  change (max 0 (f y)) ^ 2 ≤ (max 0 (f x)) ^ 2 at hy
  rw [max_eq_right hx.le] at hy
  have hle : max 0 (f y) ≤ f x := by
    nlinarith [le_max_left (0 : ℝ) (f y)]
  exact (le_max_right (0 : ℝ) (f y)).trans hle

private theorem periodic_nonpos_of_positive_maximum_derivative
    {w : ℝ → ℝ → ℝ} {p s T : ℝ} (hp : 0 < p) (hsT : s < T)
    (hper : ∀ x t, w (x + p) t = w x t)
    (hcont : ContinuousOn (fun z : ℝ × ℝ => w z.1 z.2) (Icc 0 p ×ˢ Icc s T))
    (hinit : ∀ x, w x s ≤ 0)
    (htdiff : ∀ x t, t ∈ Ioo s T → DifferentiableAt ℝ (fun τ => w x τ) t)
    (hmax : ∀ x t, t ∈ Ioo s T → IsLocalMax (fun y => w y t) x →
      0 < w x t → deriv (fun τ => w x τ) t ≤ 0) :
    ∀ x t, t ∈ Icc s T → w x t ≤ 0 := by
  let q : ℝ → ℝ → ℝ := fun x t => positiveSquare (w (p * x) t)
  have hq : ∀ x t, t ∈ Icc s T → q x t ≤ 0 := by
    apply DifferentialGeometry.Analysis.Parabolic.periodic_le_of_nonpositive_maximum_derivative hsT
    · intro x t
      dsimp only [q]
      rw [mul_add, mul_one, hper]
    · apply continuous_positiveSquare.comp_continuousOn
      apply hcont.comp (f := fun z : ℝ × ℝ => (p * z.1, z.2)) (by fun_prop)
      intro z hz
      exact ⟨⟨mul_nonneg hp.le hz.1.1, by nlinarith [hz.1.2]⟩, hz.2⟩
    · intro x
      simp [q, positiveSquare, max_eq_left (hinit (p * x))]
    · intro x t ht
      exact ((hasDerivAt_positiveSquare (w (p * x) t)).comp t
        (htdiff (p * x) t ht).hasDerivAt).differentiableAt
    · intro x t ht hqmax
      have hd := (hasDerivAt_positiveSquare (w (p * x) t)).comp t
        (htdiff (p * x) t ht).hasDerivAt
      change deriv (fun τ => positiveSquare (w (p * x) τ)) t ≤ 0
      rw [show deriv (fun τ => positiveSquare (w (p * x) τ)) t = _ from
        by simpa only [Function.comp_def] using hd.deriv]
      by_cases hw : 0 < w (p * x) t
      · have hlocal := localMax_of_positiveSquare hqmax hw
        have hlocal' : IsLocalMax (fun y => w (p * y) t) ((p * x) / p) := by
          simpa only [mul_div_cancel_left₀ x hp.ne'] using hlocal
        have hactual : IsLocalMax (fun y => w y t) (p * x) := by
          have h := hlocal'.comp_continuous (g := fun y : ℝ => y / p) (b := p * x)
            (by fun_prop : ContinuousAt (fun y : ℝ => y / p) (p * x))
          simpa only [Function.comp_def, mul_div_cancel₀ _ hp.ne'] using h
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (hmax (p * x) t ht hactual hw)
      · simp only [max_eq_left (le_of_not_gt hw), mul_zero, zero_mul, le_refl]
  intro x t ht
  have h := hq (x / p) t ht
  have hx : p * (x / p) = x := by field_simp
  change positiveSquare (w (p * (x / p)) t) ≤ 0 at h
  rw [hx] at h
  change (max 0 (w x t)) ^ 2 ≤ 0 at h
  nlinarith [le_max_left (0 : ℝ) (w x t), le_max_right (0 : ℝ) (w x t)]

private theorem primitive_hasDerivAt_on_Ioo {C : ℝ → ℝ} {s T t : ℝ}
    (hC : ContinuousOn C (Icc s T)) (ht : t ∈ Ioo s T) :
    HasDerivAt (fun r => ∫ q in s..r, C q) (C t) t := by
  have hCo : ContinuousOn C (Ioo s T) := hC.mono Ioo_subset_Icc_self
  have hi : IntervalIntegrable C volume s t :=
    ContinuousOn.intervalIntegrable_of_Icc ht.1.le
      (hC.mono (Icc_subset_Icc le_rfl ht.2.le))
  exact intervalIntegral.integral_hasDerivAt_right hi
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hCo t ht)
    (hCo.continuousAt (isOpen_Ioo.mem_nhds ht))

/-- Time-integrated periodic comparison needs a differential inequality only at
positive spatial maxima. The constant is independent of the period, and the
closed conclusion includes a degenerate time interval and both time faces. -/
theorem periodic_le_exp_integral_of_positive_maximum_deriv_le
    {w : ℝ → ℝ → ℝ} {C F : ℝ → ℝ} {p M s T : ℝ}
    (hp : 0 < p) (hsT : s ≤ T) (hM : 0 ≤ M)
    (hper : ∀ x t, w (x + p) t = w x t)
    (hcont : ContinuousOn (fun z : ℝ × ℝ => w z.1 z.2) (Icc 0 p ×ˢ Icc s T))
    (hC : ContinuousOn C (Icc s T)) (hF : ContinuousOn F (Icc s T))
    (hC0 : ∀ t ∈ Icc s T, 0 ≤ C t) (hF0 : ∀ t ∈ Icc s T, 0 ≤ F t)
    (hinit : ∀ x, w x s ≤ M)
    (htdiff : ∀ x t, t ∈ Ioo s T → DifferentiableAt ℝ (fun τ => w x τ) t)
    (hmax : ∀ x t, t ∈ Ioo s T → IsLocalMax (fun y => w y t) x →
      0 < w x t → deriv (fun τ => w x τ) t ≤ C t * w x t + F t) :
    ∀ x t, t ∈ Icc s T →
      w x t ≤ Real.exp (∫ q in s..t, C q) * (M + ∫ q in s..t, F q) := by
  rcases eq_or_lt_of_le hsT with rfl | hsT
  · intro x t ht
    have ht' : t = s := le_antisymm ht.2 ht.1
    subst t
    simpa using hinit x
  let IC : ℝ → ℝ := fun t => ∫ q in s..t, C q
  let IF : ℝ → ℝ := fun t => ∫ q in s..t, F q
  let z : ℝ → ℝ → ℝ := fun x t => Real.exp (-IC t) * w x t - M - IF t
  have hIC : ContinuousOn IC (Icc s T) := by
    simpa only [uIcc_of_le hsT.le] using
      intervalIntegral.continuousOn_primitive_interval'
        (ContinuousOn.intervalIntegrable_of_Icc hsT.le hC) left_mem_uIcc
  have hIF : ContinuousOn IF (Icc s T) := by
    simpa only [uIcc_of_le hsT.le] using
      intervalIntegral.continuousOn_primitive_interval'
        (ContinuousOn.intervalIntegrable_of_Icc hsT.le hF) left_mem_uIcc
  have hIC0 (t : ℝ) (ht : t ∈ Icc s T) : 0 ≤ IC t :=
    intervalIntegral.integral_nonneg ht.1 (fun q hq => hC0 q ⟨hq.1, hq.2.trans ht.2⟩)
  have hIF0 (t : ℝ) (ht : t ∈ Icc s T) : 0 ≤ IF t :=
    intervalIntegral.integral_nonneg ht.1 (fun q hq => hF0 q ⟨hq.1, hq.2.trans ht.2⟩)
  have hd (x t : ℝ) (ht : t ∈ Ioo s T) :
      HasDerivAt (fun τ => z x τ)
        (Real.exp (-IC t) * (deriv (fun τ => w x τ) t - C t * w x t) - F t) t := by
    have hdc := primitive_hasDerivAt_on_Ioo hC ht
    have hdf := primitive_hasDerivAt_on_Ioo hF ht
    convert (((hdc.neg.exp.mul (htdiff x t ht).hasDerivAt).sub_const M).sub hdf) using 1
    dsimp only [IC, Pi.neg_apply]
    ring
  have hz : ∀ x t, t ∈ Icc s T → z x t ≤ 0 := by
    apply periodic_nonpos_of_positive_maximum_derivative hp hsT
    · intro x t
      dsimp only [z]
      rw [hper]
    · have hc : ContinuousOn (fun q : ℝ × ℝ => IC q.2) (Icc 0 p ×ˢ Icc s T) :=
        hIC.comp continuous_snd.continuousOn (fun _ hz => hz.2)
      have hf : ContinuousOn (fun q : ℝ × ℝ => IF q.2) (Icc 0 p ×ˢ Icc s T) :=
        hIF.comp continuous_snd.continuousOn (fun _ hz => hz.2)
      exact (((Real.continuous_exp.comp_continuousOn hc.neg).mul hcont).sub
        continuousOn_const).sub hf
    · intro x
      simpa [z, IC, IF] using sub_nonpos.mpr (hinit x)
    · intro x t ht
      exact (hd x t ht).differentiableAt
    · intro x t ht hlocal hzpos
      have hwmax : IsLocalMax (fun y => w y t) x := by
        filter_upwards [hlocal] with y hy
        have hmul : Real.exp (-IC t) * w y t ≤ Real.exp (-IC t) * w x t := by
          dsimp only [z] at hy
          linarith
        exact (mul_le_mul_iff_right₀ (Real.exp_pos (-IC t))).mp
          (by simpa only [mul_comm] using hmul)
      have hwt : 0 < w x t := by
        have hmul : 0 < Real.exp (-IC t) * w x t := by
          dsimp only [z] at hzpos
          linarith [hIF0 t ⟨ht.1.le, ht.2.le⟩]
        exact (mul_pos_iff_of_pos_left (Real.exp_pos (-IC t))).mp hmul
      rw [(hd x t ht).deriv]
      have hbound := mul_le_mul_of_nonneg_left (hmax x t ht hwmax hwt)
        (Real.exp_pos (-IC t)).le
      have hE : Real.exp (-IC t) ≤ 1 := Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (hIC0 t ⟨ht.1.le, ht.2.le⟩))
      have hforce : Real.exp (-IC t) * F t ≤ F t := by
        nlinarith [hF0 t ⟨ht.1.le, ht.2.le⟩]
      nlinarith only [hbound, hforce]
  intro x t ht
  have hzt : Real.exp (-IC t) * w x t ≤ M + IF t := by
    have h := hz x t ht
    dsimp only [z] at h
    linarith
  have h := mul_le_mul_of_nonneg_left hzt (Real.exp_pos (IC t)).le
  have hcancel : Real.exp (IC t) * Real.exp (-IC t) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [← mul_assoc, hcancel, one_mul] at h
  exact h

private theorem parabolic_derivative_le_at_positive_maximum
    {w a b c f : ℝ → ℝ → ℝ} {C F : ℝ → ℝ} {x t : ℝ}
    (hx : DifferentiableAt ℝ (fun y => w y t) x)
    (hxx : DifferentiableAt ℝ (deriv (fun y => w y t)) x)
    (heq : deriv (fun τ => w x τ) t =
      a x t * deriv (deriv (fun y => w y t)) x +
      b x t * deriv (fun y => w y t) x + c x t * w x t + f x t)
    (ha : 0 ≤ a x t) (hc : |c x t| ≤ C t) (hf : |f x t| ≤ F t)
    (hmax : IsLocalMax (fun y => w y t) x) (hw : 0 < w x t) :
    deriv (fun τ => w x τ) t ≤ C t * w x t + F t := by
  have hfirst : deriv (fun y => w y t) x = 0 := hmax.hasDerivAt_eq_zero hx.hasDerivAt
  have hnegative : HasDerivAt (deriv (fun y => -w y t))
      (-deriv (deriv (fun y => w y t)) x) x := by
    apply hxx.hasDerivAt.neg.congr_of_eventuallyEq
    exact Eventually.of_forall fun _ => deriv.fun_neg
  have hsecond := DifferentialGeometry.Analysis.Parabolic.IsLocalMin.second_deriv_nonneg
    hmax.neg hx.hasDerivAt.neg hnegative
  have hdiffusion : a x t * deriv (deriv (fun y => w y t)) x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ha (by linarith)
  have hreac := mul_le_mul_of_nonneg_right ((le_abs_self (c x t)).trans hc) hw.le
  have hforce := (le_abs_self (f x t)).trans hf
  rw [heq, hfirst, mul_zero]
  linarith

/-- Signed forced periodic parabolic comparison. Actual spatial derivatives and
nonnegative diffusion produce the maximum inequalities; the drift has no bound.
No endpoint derivative, uniform ellipticity or rate extension is assumed. -/
theorem periodic_abs_le_exp_integral_of_parabolic_equation
    {w a b c f : ℝ → ℝ → ℝ} {C F : ℝ → ℝ} {p M s T : ℝ}
    (hp : 0 < p) (hsT : s ≤ T) (hM : 0 ≤ M)
    (hper : ∀ x t, w (x + p) t = w x t)
    (hcont : ContinuousOn (fun z : ℝ × ℝ => w z.1 z.2) (Icc 0 p ×ˢ Icc s T))
    (hC : ContinuousOn C (Icc s T)) (hF : ContinuousOn F (Icc s T))
    (hC0 : ∀ t ∈ Icc s T, 0 ≤ C t) (hF0 : ∀ t ∈ Icc s T, 0 ≤ F t)
    (hinit : ∀ x, |w x s| ≤ M)
    (htdiff : ∀ x t, t ∈ Ioo s T → DifferentiableAt ℝ (fun τ => w x τ) t)
    (hxdiff : ∀ x t, t ∈ Ioo s T → DifferentiableAt ℝ (fun y => w y t) x)
    (hxxdiff : ∀ x t, t ∈ Ioo s T → DifferentiableAt ℝ (deriv (fun y => w y t)) x)
    (heq : ∀ x t, t ∈ Ioo s T → deriv (fun τ => w x τ) t =
      a x t * deriv (deriv (fun y => w y t)) x +
      b x t * deriv (fun y => w y t) x + c x t * w x t + f x t)
    (ha : ∀ x t, t ∈ Ioo s T → 0 ≤ a x t)
    (hc : ∀ x t, t ∈ Ioo s T → |c x t| ≤ C t)
    (hf : ∀ x t, t ∈ Ioo s T → |f x t| ≤ F t) :
    ∀ x t, t ∈ Icc s T →
      |w x t| ≤ Real.exp (∫ q in s..t, C q) * (M + ∫ q in s..t, F q) := by
  have hupper := periodic_le_exp_integral_of_positive_maximum_deriv_le hp hsT hM
    hper hcont hC hF hC0 hF0 (fun x => (le_abs_self _).trans (hinit x)) htdiff
    (fun x t ht hmax hw => parabolic_derivative_le_at_positive_maximum
      (hxdiff x t ht) (hxxdiff x t ht) (heq x t ht) (ha x t ht) (hc x t ht)
        (hf x t ht) hmax hw)
  have hnegspace (t : ℝ) : deriv (fun y => -w y t) = fun y => -deriv (fun z => w z t) y :=
    funext fun _ => deriv.fun_neg
  have hnegsecond (x t : ℝ) (ht : t ∈ Ioo s T) :
      DifferentiableAt ℝ (deriv (fun y => -w y t)) x := by
    rw [hnegspace]
    exact (hxxdiff x t ht).neg
  have hnegeq (x t : ℝ) (ht : t ∈ Ioo s T) :
      deriv (fun τ => -w x τ) t =
        a x t * deriv (deriv (fun y => -w y t)) x +
        b x t * deriv (fun y => -w y t) x + c x t * (-w x t) + (-f x t) := by
    rw [hnegspace]
    simp only [deriv.fun_neg]
    rw [heq x t ht]
    ring
  have hlower := periodic_le_exp_integral_of_positive_maximum_deriv_le
    (w := fun x t => -w x t) hp hsT hM
    (fun x t => congrArg Neg.neg (hper x t)) hcont.neg hC hF hC0 hF0
    (fun x => (neg_le_abs _).trans (hinit x))
    (fun x t ht => (htdiff x t ht).neg)
    (fun x t ht hmax hw => parabolic_derivative_le_at_positive_maximum
      (w := fun x t => -w x t) (f := fun x t => -f x t)
      ((hxdiff x t ht).neg) (hnegsecond x t ht) (hnegeq x t ht)
        (ha x t ht) (hc x t ht) (by simpa only [abs_neg] using hf x t ht) hmax hw)
  intro x t ht
  exact abs_le.mpr ⟨by linarith [hlower x t ht], hupper x t ht⟩

end RicciFlow.Analysis.Parabolic
