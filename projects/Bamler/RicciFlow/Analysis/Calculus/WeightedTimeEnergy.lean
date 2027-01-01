/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.RationalTimeCutoff

/-!
# Weighted time-energy integration with a rational cutoff

A differential energy inequality and a freely adjustable boundary estimate
imply a logarithmic integral bound. The proof uses the inequality form of
the fundamental theorem of calculus, so it does not assume integrability
or continuity of the energy derivative.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory

namespace RicciFlow.Analysis.Calculus

private theorem cutoff_boundary_absorb {τ L C η η' E G : ℝ}
    (hτ : 0 < τ) (hL : 0 < L) (hC : 0 ≤ C) (hη : η ∈ Icc (0 : ℝ) 1)
    (hdη : |η'| ≤ 1 / τ)
    (henergy : ∀ β : ℝ, 0 < β → |E| ≤ L * β * τ ^ 2 * G + C * (β + 1 / β)) :
    16 * |η * η' * E| ≤ η ^ 2 * τ * G / 2 + (C / (2 * L) + 512 * L * C) / τ := by
  rcases hη.1.eq_or_lt with hzero | hpos
  · have hc : 0 ≤ (C / (2 * L) + 512 * L * C) / τ := by positivity
    simpa [← hzero] using hc
  have hβ : 0 < η / (32 * L) := div_pos hpos (by positivity)
  have he := henergy (η / (32 * L)) hβ
  have hm := mul_le_mul_of_nonneg_left he (show 0 ≤ 16 * η / τ by positivity)
  have halgebra : (16 * η / τ) *
      (L * (η / (32 * L)) * τ ^ 2 * G + C * (η / (32 * L) + 1 / (η / (32 * L)))) =
      η ^ 2 * τ * G / 2 + (C / (2 * L * τ)) * η ^ 2 + 512 * L * C / τ := by
    field_simp [hτ.ne', hL.ne', hpos.ne']
    ring
  rw [halgebra] at hm
  have hp : |η * η' * E| ≤ (η / τ) * |E| := by
    calc
      _ = η * |η'| * |E| := by rw [abs_mul, abs_mul, abs_of_pos hpos]
      _ ≤ η * (1 / τ) * |E| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdη hpos.le) (abs_nonneg E)
      _ = _ := by ring
  have hp16 := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 16)
  have hηsq : η ^ 2 ≤ 1 := by
    nlinarith only [hη.2, mul_nonneg hη.1 (sub_nonneg.mpr hη.2)]
  have hc := mul_le_mul_of_nonneg_left hηsq (show 0 ≤ C / (2 * L * τ) by positivity)
  have hconst : C / (2 * L * τ) + 512 * L * C / τ =
      (C / (2 * L) + 512 * L * C) / τ := by ring
  have heq : 16 * (η / τ * |E|) = (16 * η / τ) * |E| := by ring
  linarith only [hm, hp16, hc, hconst, heq]

/-- Integrating the source inequality absorbs the cutoff boundary term.
Only the energy itself is continuous on the closed interval; its derivative
need not be known to be continuous or integrable. -/
theorem integral_cutoff_time_energy_le
    {T A B Csrc Cbnd L : ℝ} {E G : ℝ → ℝ}
    (hB : 0 < B) (hBA : B ≤ A) (hL : 0 < L) (hsrc : 0 ≤ Csrc) (hbnd : 0 ≤ Cbnd)
    (hE : ContinuousOn E (Icc (T - A) (T - B)))
    (hEd : ∀ t ∈ Ioo (T - A) (T - B), DifferentiableAt ℝ E t)
    (hG : ContinuousOn G (Icc (T - A) (T - B)))
    (hsource : ∀ t ∈ Ioo (T - A) (T - B),
      -deriv E t ≤ Csrc / (T - t) - (T - t) * G t / 8)
    (hboundary : ∀ t ∈ Ioo (T - A) (T - B), ∀ β : ℝ, 0 < β →
      |E t| ≤ L * β * (T - t) ^ 2 * G t + Cbnd * (β + 1 / β)) :
    (∫ t in (T - A)..(T - B), (backwardTimeCutoff T A B t) ^ 2 * (T - t) * G t) ≤
      2 * (8 * Csrc + Cbnd / (2 * L) + 512 * L * Cbnd) * (Real.log A - Real.log B) := by
  let η := backwardTimeCutoff T A B
  let C := 8 * Csrc + Cbnd / (2 * L) + 512 * L * Cbnd
  let J := Icc (T - A) (T - B)
  have hA : 0 < A := hB.trans_le hBA
  have hab : T - A ≤ T - B := sub_le_sub_left hBA T
  have htime (t : ℝ) (ht : t ∈ J) : T - t ∈ Icc B A := by
    constructor <;> linarith only [ht.1, ht.2]
  have hτ (t : ℝ) (ht : t ∈ J) : 0 < T - t := hB.trans_le (htime t ht).1
  have hηd (t : ℝ) (ht : t ∈ J) : HasDerivAt η (1 / A - B / (T - t) ^ 2) t :=
    backwardTimeCutoff_hasDerivAt hA.ne' (hτ t ht).ne'
  have hηc : ContinuousOn η J := fun t ht => (hηd t ht).continuousAt.continuousWithinAt
  have hrecip : ContinuousOn (fun t : ℝ => 1 / (T - t)) J :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id) (fun t ht => (hτ t ht).ne')
  have henergyc : ContinuousOn (fun t => (η t) ^ 2 * (T - t) * G t) J :=
    ((hηc.pow 2).mul (continuousOn_const.sub continuousOn_id)).mul hG
  have htestc : ContinuousOn (fun t => 8 * ((η t) ^ 2 * E t)) J :=
    continuousOn_const.mul ((hηc.pow 2).mul hE)
  have htestd (t : ℝ) (ht : t ∈ Ioo (T - A) (T - B)) :
      HasDerivAt (fun s => 8 * ((η s) ^ 2 * E s))
        (8 * (2 * η t * deriv η t * E t + (η t) ^ 2 * deriv E t)) t := by
    have hd := (((hηd t (Ioo_subset_Icc_self ht)).pow 2).mul (hEd t ht).hasDerivAt).const_mul 8
    apply hd.congr_deriv
    rw [(hηd t (Ioo_subset_Icc_self ht)).deriv]
    simp only [Pi.pow_apply]
    ring
  have hbound (t : ℝ) (ht : t ∈ Ioo (T - A) (T - B)) :
      (1 / 2 : ℝ) * ((η t) ^ 2 * (T - t) * G t) - C * (1 / (T - t)) ≤
        8 * (2 * η t * deriv η t * E t + (η t) ^ 2 * deriv E t) := by
    have htc := Ioo_subset_Icc_self ht
    have hτt := hτ t htc
    have hη := backwardTimeCutoff_mem_Icc hA hB (htime t htc)
    have hb := cutoff_boundary_absorb (hτ t htc) hL hbnd hη
      (abs_deriv_backwardTimeCutoff_le hA hB (htime t htc)) (hboundary t ht)
    have hs := mul_le_mul_of_nonneg_left (hsource t ht) (show 0 ≤ 8 * (η t) ^ 2 by positivity)
    have hηsq : (η t) ^ 2 ≤ 1 := by
      nlinarith only [hη.2, mul_nonneg hη.1 (sub_nonneg.mpr hη.2)]
    have hc := mul_le_mul_of_nonneg_left hηsq
      (show 0 ≤ 8 * Csrc / (T - t) by positivity)
    have ha := neg_le_abs (η t * deriv η t * E t)
    dsimp only [C]
    have he : (8 * Csrc + Cbnd / (2 * L) + 512 * L * Cbnd) * (1 / (T - t)) =
        8 * Csrc / (T - t) + (Cbnd / (2 * L) + 512 * L * Cbnd) / (T - t) := by ring
    rw [he]
    change 16 * |η t * deriv η t * E t| ≤
      (η t) ^ 2 * (T - t) * G t / 2 + (Cbnd / (2 * L) + 512 * L * Cbnd) / (T - t) at hb
    simp only [div_eq_mul_inv] at hb hs hc ⊢
    nlinarith only [hb, hs, hc, ha]
  have hφc : ContinuousOn (fun t => (1 / 2 : ℝ) * ((η t) ^ 2 * (T - t) * G t) -
      C * (1 / (T - t))) J :=
    (continuousOn_const.mul henergyc).sub (continuousOn_const.mul hrecip)
  have hi := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab htestc
    (fun t ht => (htestd t ht).hasDerivWithinAt)
    (hφc.integrableOn_Icc) hbound
  have hend := backwardTimeCutoff_endpoints (T := T) hA.ne' hB.ne'
  change η (T - A) = 0 ∧ η (T - B) = 0 at hend
  rw [hend.1, hend.2] at hi
  norm_num only [zero_pow, zero_mul, sub_self] at hi
  rw [intervalIntegral.integral_sub
      ((henergyc.intervalIntegrable_of_Icc hab).const_mul (1 / 2 : ℝ))
      ((hrecip.intervalIntegrable_of_Icc hab).const_mul C),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_reciprocal_backward_time hB hBA] at hi
  change (∫ t in (T - A)..(T - B), (η t) ^ 2 * (T - t) * G t) ≤
    2 * C * (Real.log A - Real.log B)
  linarith only [hi]

/-- The cutoff estimate gives logarithmic energy control on the interior
parabolic band, at arbitrary radius and base time. -/
theorem integral_inner_time_energy_le_log
    {T r θ Csrc Cbnd L : ℝ} {E G : ℝ → ℝ}
    (hr : 0 < r) (hθ : θ ∈ Ioc (0 : ℝ) (1 / 2))
    (hL : 0 < L) (hsrc : 0 ≤ Csrc) (hbnd : 0 ≤ Cbnd)
    (hE : ContinuousOn E (Icc (T - (19 / 10) * r ^ 2) (T - θ * r ^ 2 / 2)))
    (hEd : ∀ t ∈ Ioo (T - (19 / 10) * r ^ 2) (T - θ * r ^ 2 / 2),
      DifferentiableAt ℝ E t)
    (hG : ContinuousOn G (Icc (T - (19 / 10) * r ^ 2) (T - θ * r ^ 2 / 2)))
    (hGpos : ∀ t ∈ Icc (T - (19 / 10) * r ^ 2) (T - θ * r ^ 2 / 2), 0 ≤ G t)
    (hsource : ∀ t ∈ Ioo (T - (19 / 10) * r ^ 2) (T - θ * r ^ 2 / 2),
      -deriv E t ≤ Csrc / (T - t) - (T - t) * G t / 8)
    (hboundary : ∀ t ∈ Ioo (T - (19 / 10) * r ^ 2) (T - θ * r ^ 2 / 2), ∀ β : ℝ, 0 < β →
      |E t| ≤ L * β * (T - t) ^ 2 * G t + Cbnd * (β + 1 / β)) :
    (∫ t in (T - (11 / 10) * r ^ 2)..(T - θ * r ^ 2), (T - t) * G t) ≤
      136 * (8 * Csrc + Cbnd / (2 * L) + 512 * L * Cbnd) * |Real.log θ| := by
  let A := (19 / 10 : ℝ) * r ^ 2
  let B := θ * r ^ 2 / 2
  let l := T - (11 / 10 : ℝ) * r ^ 2
  let u := T - θ * r ^ 2
  let η := backwardTimeCutoff T A B
  let C := 8 * Csrc + Cbnd / (2 * L) + 512 * L * Cbnd
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; exact div_pos (mul_pos hθ.1 hr2) two_pos
  have hθr := mul_le_mul_of_nonneg_right hθ.2 hr2.le
  have hBA : B ≤ A := by dsimp only [A, B]; nlinarith only [hθr, hr2]
  have hab : T - A ≤ T - B := sub_le_sub_left hBA T
  have hlo : T - A ≤ l := by dsimp only [A, l]; linarith only [hr2]
  have hlu : l ≤ u := by dsimp only [l, u]; nlinarith only [hθr, hr2]
  have hhi : u ≤ T - B := by
    dsimp only [u, B]
    nlinarith only [mul_pos hθ.1 hr2]
  have hsub : Icc l u ⊆ Icc (T - A) (T - B) := Icc_subset_Icc hlo hhi
  have htime (t : ℝ) (ht : t ∈ Icc (T - A) (T - B)) : T - t ∈ Icc B A := by
    constructor <;> linarith only [ht.1, ht.2]
  have hτ (t : ℝ) (ht : t ∈ Icc (T - A) (T - B)) : 0 < T - t := hB.trans_le (htime t ht).1
  have hηc : ContinuousOn η (Icc (T - A) (T - B)) := fun t ht =>
    (backwardTimeCutoff_hasDerivAt hA.ne' (hτ t ht).ne').continuousAt.continuousWithinAt
  have hFc : ContinuousOn (fun t => (T - t) * G t) (Icc (T - A) (T - B)) :=
    (continuousOn_const.sub continuousOn_id).mul hG
  have hWc := (hηc.pow 2).mul hFc
  have hpoint (t : ℝ) (ht : t ∈ Icc l u) :
      (16 / 361 : ℝ) * ((T - t) * G t) ≤ (η t) ^ 2 * ((T - t) * G t) := by
    have hη := backwardTimeCutoff_ge_inner hA hB
      (show 2 * B ≤ T - t by dsimp only [B, u] at ht ⊢; linarith only [ht.2])
      (show T - t ≤ (11 / 19) * A by dsimp only [A, l] at ht ⊢; linarith only [ht.1])
    have hs := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 4 / 19) hη
    have hs' : (16 / 361 : ℝ) ≤ (η t) ^ 2 := by nlinarith only [hs]
    exact mul_le_mul_of_nonneg_right hs' (mul_nonneg (hτ t (hsub ht)).le (hGpos t (hsub ht)))
  have hinner := intervalIntegral.integral_mono_on (μ := volume) hlu
    (((hFc.mono hsub).intervalIntegrable_of_Icc hlu).const_mul (16 / 361 : ℝ))
    ((hWc.mono hsub).intervalIntegrable_of_Icc hlu) hpoint
  rw [intervalIntegral.integral_const_mul] at hinner
  have houter := intervalIntegral.integral_mono_interval hlo hlu hhi
    (show 0 ≤ᵐ[volume.restrict (Ioc (T - A) (T - B))]
        (fun t => (η t) ^ 2 * ((T - t) * G t)) from by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg (sq_nonneg _) (mul_nonneg
        (hτ t (Ioc_subset_Icc_self ht)).le (hGpos t (Ioc_subset_Icc_self ht))))
    (hWc.intervalIntegrable_of_Icc hab)
  have hcut := integral_cutoff_time_energy_le hB hBA hL hsrc hbnd hE hEd hG hsource hboundary
  have hlog : Real.log A - Real.log B ≤ 3 * |Real.log θ| := by
    have hratio : A / B = (19 / 5 : ℝ) / θ := by
      dsimp only [A, B]
      field_simp [hr.ne', hθ.1.ne']
      ring
    rw [← Real.log_div hA.ne' hB.ne', hratio,
      Real.log_div (by norm_num : (19 / 5 : ℝ) ≠ 0) hθ.1.ne']
    have hhalf := Real.log_le_log hθ.1 hθ.2
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at hhalf
    have hfour := Real.log_le_log (by norm_num : (0 : ℝ) < 19 / 5)
      (by norm_num : (19 / 5 : ℝ) ≤ 4)
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow] at hfour
    have hθlog : Real.log θ ≤ 0 := by
      have hh := Real.log_le_log hθ.1 (hθ.2.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
      simpa only [Real.log_one] using hh
    rw [abs_of_nonpos hθlog]
    norm_num only [Nat.cast_ofNat] at hfour
    linarith only [hhalf, hfour]
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hlogmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC)
  have hpos := mul_nonneg hC (abs_nonneg (Real.log θ))
  change (∫ t in (T - A)..(T - B), (η t) ^ 2 * (T - t) * G t) ≤
    2 * C * (Real.log A - Real.log B) at hcut
  simp only [Pi.mul_apply, Pi.pow_apply] at hinner
  simp only [mul_assoc] at hcut
  change (∫ t in l..u, (T - t) * G t) ≤ 136 * C * |Real.log θ|
  nlinarith only [hinner, houter, hcut, hlogmul, hpos]

/-- Reciprocal time has logarithmic integral on the enlarged inner band. -/
theorem integral_reciprocal_inner_time_le_log {T r θ : ℝ}
    (hr : 0 < r) (hθ : θ ∈ Ioc (0 : ℝ) (1 / 2)) :
    (∫ t in (T - (11 / 10) * r ^ 2)..(T - θ * r ^ 2), 1 / (T - t)) ≤
      2 * |Real.log θ| := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hA : 0 < (11 / 10 : ℝ) * r ^ 2 := by positivity
  have hB : 0 < θ * r ^ 2 := mul_pos hθ.1 hr2
  have hBA : θ * r ^ 2 ≤ (11 / 10 : ℝ) * r ^ 2 :=
    mul_le_mul_of_nonneg_right (hθ.2.trans (by norm_num)) hr2.le
  rw [integral_reciprocal_backward_time hB hBA, ← Real.log_div hA.ne' hB.ne']
  have hratio : ((11 / 10 : ℝ) * r ^ 2) / (θ * r ^ 2) = (11 / 10 : ℝ) / θ := by
    field_simp [hr.ne', hθ.1.ne']
  rw [hratio, Real.log_div (by norm_num : (11 / 10 : ℝ) ≠ 0) hθ.1.ne']
  have hhalf := Real.log_le_log hθ.1 hθ.2
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at hhalf
  have htwo := Real.log_le_log (by norm_num : (0 : ℝ) < 11 / 10)
    (by norm_num : (11 / 10 : ℝ) ≤ 2)
  have hneg : Real.log θ ≤ 0 := by
    have hh := Real.log_le_log hθ.1 (hθ.2.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
    simpa only [Real.log_one] using hh
  rw [abs_of_nonpos hneg]
  linarith only [hhalf, htwo]

end RicciFlow.Analysis.Calculus
