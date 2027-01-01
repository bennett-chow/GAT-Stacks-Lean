/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.IteratedDeriv.Rescale
import RicciFlow.Analysis.Calculus.IteratedDeriv.Polynomial
import RicciFlow.Analysis.Integration.IntervalIntegral.IteratedParts
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Endpoint interpolation from an absolute integral and a higher derivative
-/

namespace EndpointInterpolation

open Polynomial intervalIntegral

/-- The endpoint weight primitive: its first n jets vanish at zero, and its first n+1 jets
vanish at one. Its nth derivative at zero is n!. -/
noncomputable def endpointPolynomial (n : ℕ) : Polynomial ℝ :=
  X ^ n * (1 - X) ^ (n + 1)

theorem endpointPolynomial_left_zero {n j : ℕ} (hj : j < n) :
    (derivative^[j] (endpointPolynomial n)).eval 0 = 0 := by
  have hd : (X : Polynomial ℝ) ^ (n - j) ∣ derivative^[j] (endpointPolynomial n) :=
    pow_sub_dvd_iterate_derivative_of_pow_dvd j (by
      exact dvd_mul_right _ _)
  obtain ⟨p, hp⟩ := hd
  rw [hp]
  simp [(Nat.sub_pos_of_lt hj).ne']

theorem endpointPolynomial_right_zero {n j : ℕ} (hj : j < n + 1) :
    (derivative^[j] (endpointPolynomial n)).eval 1 = 0 := by
  have hd : (1 - X : Polynomial ℝ) ^ (n + 1 - j) ∣
      derivative^[j] (endpointPolynomial n) :=
    pow_sub_dvd_iterate_derivative_of_pow_dvd j (by
      exact dvd_mul_left _ _)
  obtain ⟨p, hp⟩ := hd
  rw [hp]
  simp [(Nat.sub_pos_of_lt hj).ne']

theorem endpointPolynomial_left_top (n : ℕ) :
    (derivative^[n] (endpointPolynomial n)).eval 0 = (n.factorial : ℝ) := by
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
  simp [endpointPolynomial, coeff_X_pow_mul', coeff_zero_eq_eval_zero,
    Nat.descFactorial_self]

theorem endpoint_polynomial_identity
    {n : ℕ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Set.Icc 0 1)) :
    (n.factorial : ℝ) * f 0 =
      -(∫ x in (0 : ℝ)..1, (derivative^[n + 1] (endpointPolynomial n)).eval x * f x) +
      (-1 : ℝ) ^ (n + 1) * ∫ x in (0 : ℝ)..1,
        (endpointPolynomial n).eval x * iteratedDerivWithin (n + 1) f (Set.Icc 0 1) x := by
  have hs : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hA : ContDiffOn ℝ (n + 1 : ℕ)
      (fun x => (endpointPolynomial n).eval x) (Set.Icc 0 1) := by
    simp only [endpointPolynomial, eval_mul, eval_pow, eval_X, eval_sub, eval_one]
    fun_prop
  have ha : ∀ j < n, iteratedDerivWithin j
      (fun x => (endpointPolynomial n).eval x) (Set.Icc 0 1) 0 = 0 := by
    intro j hj
    rw [Polynomial.iteratedDerivWithin_eval hs ⟨le_rfl, zero_le_one⟩]
    exact endpointPolynomial_left_zero hj
  have hb : ∀ j < n + 1, iteratedDerivWithin j
      (fun x => (endpointPolynomial n).eval x) (Set.Icc 0 1) 1 = 0 := by
    intro j hj
    rw [Polynomial.iteratedDerivWithin_eval hs ⟨zero_le_one, le_rfl⟩]
    exact endpointPolynomial_right_zero hj
  have parts := integral_iteratedDerivWithin_mul_endpoint zero_lt_one hA hf ha hb
  rw [Polynomial.iteratedDerivWithin_eval hs ⟨le_rfl, zero_le_one⟩,
    endpointPolynomial_left_top] at parts
  have heq : (∫ x in (0 : ℝ)..1, iteratedDerivWithin (n + 1)
      (fun y => (endpointPolynomial n).eval y) (Set.Icc 0 1) x * f x) =
      ∫ x in (0 : ℝ)..1, (derivative^[n + 1] (endpointPolynomial n)).eval x * f x := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [Polynomial.iteratedDerivWithin_eval hs]
    simpa only [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hx
  rw [heq] at parts
  linarith

theorem endpoint_polynomial_identity_rescaled
    {n : ℕ} {f : ℝ → ℝ} {h H : ℝ}
    (hH : 0 < H) (hh : 0 ≤ h) (hhH : h ≤ H)
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Set.Icc 0 H)) :
    (n.factorial : ℝ) * f 0 =
      -(∫ x in (0 : ℝ)..1,
        (derivative^[n + 1] (endpointPolynomial n)).eval x * f (h * x)) +
      (-1 : ℝ) ^ (n + 1) * h ^ (n + 1) * ∫ x in (0 : ℝ)..1,
        (endpointPolynomial n).eval x *
          iteratedDerivWithin (n + 1) f (Set.Icc 0 H) (h * x) := by
  have hmap : Set.MapsTo (fun x => h * x) (Set.Icc (0 : ℝ) 1) (Set.Icc 0 H) := by
    intro x hx
    exact ⟨mul_nonneg hh hx.1,
      (mul_le_mul_of_nonneg_left hx.2 hh).trans (by simpa)⟩
  have hg : ContDiffOn ℝ (n + 1 : ℕ) (fun x => f (h * x)) (Set.Icc 0 1) :=
    hf.comp (by fun_prop) hmap
  have parts := endpoint_polynomial_identity hg
  simp only [mul_zero] at parts
  have heq : (∫ x in (0 : ℝ)..1, (endpointPolynomial n).eval x *
      iteratedDerivWithin (n + 1) (fun y => f (h * y)) (Set.Icc 0 1) x) =
      h ^ (n + 1) * ∫ x in (0 : ℝ)..1, (endpointPolynomial n).eval x *
        iteratedDerivWithin (n + 1) f (Set.Icc 0 H) (h * x) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    have hx' : x ∈ Set.Icc (0 : ℝ) 1 := by
      simpa only [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hx
    rw [iteratedDerivWithin_rescale_Icc hH hh hhH hf hx', smul_eq_mul]
    ring
  rw [heq] at parts
  simpa only [mul_assoc] using parts

theorem endpointPolynomial_abs_le_one (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(endpointPolynomial n).eval x| ≤ 1 := by
  have hsub : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hsub' : 1 - x ≤ 1 := sub_le_self _ hx.1
  simp only [endpointPolynomial, eval_mul, eval_pow, eval_X, eval_sub, eval_one]
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg hsub _))]
  calc
    _ ≤ 1 * 1 := mul_le_mul (pow_le_one₀ hx.1 hx.2) (pow_le_one₀ hsub hsub')
      (pow_nonneg hsub _) zero_le_one
    _ = 1 := mul_one _

theorem endpoint_polynomial_integral_bound
    {n : ℕ} {f : ℝ → ℝ} {h H M B : ℝ}
    (hh : 0 < h) (hhH : h ≤ H)
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Set.Icc 0 H))
    (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |(derivative^[n + 1] (endpointPolynomial n)).eval x| ≤ M)
    (hderiv : ∀ x ∈ Set.Icc 0 H,
      |iteratedDerivWithin (n + 1) f (Set.Icc 0 H) x| ≤ B) :
    (n.factorial : ℝ) * |f 0| ≤
      M / h * (∫ x in (0 : ℝ)..h, |f x|) + B * h ^ (n + 1) := by
  have hH : 0 < H := hh.trans_le hhH
  have hmap : Set.MapsTo (fun x => h * x) (Set.Icc (0 : ℝ) 1) (Set.Icc 0 H) := by
    intro x hx
    exact ⟨mul_nonneg hh.le hx.1,
      (mul_le_mul_of_nonneg_left hx.2 hh.le).trans (by simpa)⟩
  have hfc : ContinuousOn (fun x => f (h * x)) (Set.Icc (0 : ℝ) 1) :=
    hf.continuousOn.comp (by fun_prop) hmap
  have hfirst : |∫ x in (0 : ℝ)..1,
      (derivative^[n + 1] (endpointPolynomial n)).eval x * f (h * x)| ≤
      M / h * (∫ x in (0 : ℝ)..h, |f x|) := by
    have hbound := intervalIntegral.norm_integral_le_of_norm_le
      (a := (0 : ℝ)) (b := 1) (μ := MeasureTheory.volume) zero_le_one
      (f := fun x => (derivative^[n + 1] (endpointPolynomial n)).eval x * f (h * x))
      (g := fun x => M * |f (h * x)|)
      (Filter.Eventually.of_forall (fun x hx => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hM x ⟨hx.1.le, hx.2⟩) (abs_nonneg _)))
      ((hfc.abs.intervalIntegrable_of_Icc zero_le_one).const_mul M)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun x => |f x|) hh.ne',
      mul_zero, mul_one, smul_eq_mul, Real.norm_eq_abs] at hbound
    simpa only [div_eq_mul_inv, mul_assoc] using hbound
  have hsecond : |∫ x in (0 : ℝ)..1,
      (endpointPolynomial n).eval x *
        iteratedDerivWithin (n + 1) f (Set.Icc 0 H) (h * x)| ≤ B := by
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := B)
      (f := fun x => (endpointPolynomial n).eval x *
        iteratedDerivWithin (n + 1) f (Set.Icc 0 H) (h * x)) (fun x hx => by
        have hx'' : x ∈ Set.Ioc (0 : ℝ) 1 := by
          simpa only [Set.uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hx
        have hx' : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx''.1.le, hx''.2⟩
        rw [Real.norm_eq_abs, abs_mul]
        calc
          _ ≤ 1 * B := mul_le_mul (endpointPolynomial_abs_le_one n hx')
            (hderiv _ (hmap hx')) (abs_nonneg _) zero_le_one
          _ = B := one_mul _)
    simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hbound
  have heq := endpoint_polynomial_identity_rescaled hH hh.le hhH hf
  calc
    (n.factorial : ℝ) * |f 0| = |(n.factorial : ℝ) * f 0| := by
      simp only [abs_mul, Nat.abs_cast]
    _ ≤ |∫ x in (0 : ℝ)..1,
        (derivative^[n + 1] (endpointPolynomial n)).eval x * f (h * x)| +
        h ^ (n + 1) * |∫ x in (0 : ℝ)..1, (endpointPolynomial n).eval x *
          iteratedDerivWithin (n + 1) f (Set.Icc 0 H) (h * x)| := by
      rw [heq]
      convert (abs_add_le (α := ℝ) _ _) using 1
      simp [abs_mul, abs_pow, abs_of_pos hh]
    _ ≤ M / h * (∫ x in (0 : ℝ)..h, |f x|) + h ^ (n + 1) * B :=
      add_le_add hfirst (mul_le_mul_of_nonneg_left hsecond (pow_nonneg hh.le _))
    _ = _ := by ring

/-- Coefficient-sum bound for the unnormalized endpoint averaging weight. -/
noncomputable def endpointWeightBound (n : ℕ) : ℝ :=
  (derivative^[n + 1] (endpointPolynomial n)).sum (fun _ a => |a|)

theorem endpointWeightBound_nonneg (n : ℕ) : 0 ≤ endpointWeightBound n := by
  unfold endpointWeightBound
  rw [Polynomial.sum_def]
  exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem endpointPolynomial_derivative_abs_le (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(derivative^[n + 1] (endpointPolynomial n)).eval x| ≤ endpointWeightBound n := by
  rw [endpointWeightBound, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [abs_mul, abs_pow, abs_of_nonneg hx.1]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)

/-- The arbitrary-scale bound uses the original interval for every derivative. -/
theorem endpoint_integral_bound
    {n : ℕ} {f : ℝ → ℝ} {h H B : ℝ}
    (hh : 0 < h) (hhH : h ≤ H)
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Set.Icc 0 H))
    (hderiv : ∀ x ∈ Set.Icc 0 H,
      |iteratedDerivWithin (n + 1) f (Set.Icc 0 H) x| ≤ B) :
    (n.factorial : ℝ) * |f 0| ≤
      endpointWeightBound n / h * (∫ x in (0 : ℝ)..H, |f x|) + B * h ^ (n + 1) := by
  have hb := endpoint_polynomial_integral_bound hh hhH hf
    (fun _ hx => endpointPolynomial_derivative_abs_le n hx) hderiv
  have hi := intervalIntegral.integral_mono_interval (μ := MeasureTheory.volume)
    (a := (0 : ℝ)) (b := h) (c := 0) (d := H) le_rfl hh.le hhH
    (Filter.Eventually.of_forall (fun x => abs_nonneg (f x)))
    (hf.continuousOn.abs.intervalIntegrable_of_Icc (hh.le.trans hhH))
  exact hb.trans (add_le_add
    (mul_le_mul_of_nonneg_left hi (div_nonneg (endpointWeightBound_nonneg n) hh.le))
    (le_refl _))

private theorem optimized_positive_scale
    {k : ℕ} {X M E B H : ℝ} (hM : 0 ≤ M) (hE : 0 < E) (hB : 0 < B) (hH : 0 < H)
    (hscale : ∀ h : ℝ, 0 < h → h ≤ H → X ≤ M / h * E + B * h ^ k) :
    X ≤ (M + 1) * (E / H + B ^ (1 / ((k : ℝ) + 1)) * E ^ ((k : ℝ) / (k + 1))) := by
  let r : ℝ := (E / B) ^ (1 / ((k : ℝ) + 1))
  let T : ℝ := B ^ (1 / ((k : ℝ) + 1)) * E ^ ((k : ℝ) / (k + 1))
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hE hB) _
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hpow : r ^ (k + 1) = E / B := by
    simpa only [r, one_div, Nat.cast_succ] using
      Real.rpow_inv_natCast_pow (div_nonneg hE.le hB.le) (Nat.succ_ne_zero k)
  have hprod : r * T = E := by
    dsimp [r, T]
    rw [Real.div_rpow hE.le hB.le]
    have hBn : B ^ (1 / ((k : ℝ) + 1)) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
    calc
      _ = E ^ (1 / ((k : ℝ) + 1)) * E ^ ((k : ℝ) / (k + 1)) := by
        field_simp
      _ = E := by
        rw [← Real.rpow_add hE]
        have hexp : 1 / ((k : ℝ) + 1) + (k : ℝ) / (k + 1) = 1 := by
          field_simp
          ring
        rw [hexp, Real.rpow_one]
  have hquot : E / r = T := (div_eq_iff hr.ne').mpr (by linarith [hprod])
  have hbalance : B * r ^ k = E / r := by
    apply (eq_div_iff hr.ne').mpr
    rw [mul_assoc, ← pow_succ, hpow]
    field_simp
  by_cases hHr : H ≤ r
  · have hpower : B * H ^ (k + 1) ≤ E := by
      calc
        _ ≤ B * r ^ (k + 1) := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hH.le hHr _) hB.le
        _ = E := by rw [hpow]; field_simp
    have hlast : B * H ^ k ≤ E / H := by
      apply (le_div_iff₀ hH).mpr
      simpa only [mul_assoc, ← pow_succ] using hpower
    calc
      X ≤ M / H * E + B * H ^ k := hscale H hH le_rfl
      _ ≤ M / H * E + E / H := add_le_add le_rfl hlast
      _ = (M + 1) * (E / H) := by ring
      _ ≤ (M + 1) * (E / H + T) := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right hT) (by positivity)
  · have hsmall := hscale r hr (le_of_not_ge hHr)
    rw [hbalance, hquot] at hsmall
    calc
      X ≤ M / r * E + T := hsmall
      _ = M * (E / r) + T := by ring
      _ = (M + 1) * T := by rw [hquot]; ring
      _ ≤ (M + 1) * (E / H + T) := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (div_nonneg hE.le hH.le)) (by positivity)

/-- An explicit constant for derivative order `k`: the coefficient sum of the normalized
averaging weight, plus the factorial-normalized remainder bound. -/
noncomputable def endpointInterpolationConstant (k : ℕ) : ℝ :=
  (endpointWeightBound (k - 1) + 1) / ((k - 1).factorial : ℝ)

theorem endpointInterpolationConstant_pos (k : ℕ) : 0 < endpointInterpolationConstant k := by
  unfold endpointInterpolationConstant
  have hfac : 0 < ((k - 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (k - 1)
  exact div_pos (by have := endpointWeightBound_nonneg (k - 1); positivity) hfac

/-- Endpoint interpolation on the actual closed interval, using only within derivatives.
The constant depends on the order alone. Both zero-mass and zero-derivative cases are included. -/
theorem endpoint_integral_interpolation
    {k : ℕ} (hk : 1 ≤ k) {H B : ℝ} {f : ℝ → ℝ}
    (hH : 0 < H) (hB : 0 ≤ B) (hf : ContDiffOn ℝ k f (Set.Icc 0 H))
    (hderiv : ∀ x ∈ Set.Icc 0 H, |iteratedDerivWithin k f (Set.Icc 0 H) x| ≤ B) :
    |f 0| ≤ endpointInterpolationConstant k *
      ((∫ x in (0 : ℝ)..H, |f x|) / H +
        B ^ (1 / ((k : ℝ) + 1)) * (∫ x in (0 : ℝ)..H, |f x|) ^ ((k : ℝ) / (k + 1))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let E : ℝ := ∫ x in (0 : ℝ)..H, |f x|
  let M : ℝ := endpointWeightBound n
  let S : ℝ := E / H + B ^ (1 / ((n.succ : ℝ) + 1)) * E ^ ((n.succ : ℝ) / (n.succ + 1))
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg hH.le (fun _ _ => abs_nonneg _)
  have hM : 0 ≤ M := endpointWeightBound_nonneg n
  have hfac : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hbound : (n.factorial : ℝ) * |f 0| ≤ (M + 1) * S := by
    by_cases hzero : E = 0
    · have hfzero : f 0 = 0 := by
        by_contra hn
        have hp := intervalIntegral.integral_pos hH hf.continuousOn.abs
          (fun _ _ => abs_nonneg _) ⟨0, ⟨le_rfl, hH.le⟩, abs_pos.mpr hn⟩
        change 0 < E at hp
        linarith
      rw [hfzero, abs_zero, mul_zero]
      dsimp [S]
      positivity
    · have hEpos : 0 < E := lt_of_le_of_ne hE (Ne.symm hzero)
      by_cases hBzero : B = 0
      · have hb := endpoint_integral_bound hH le_rfl hf hderiv
        have hEH : 0 ≤ E / H := div_nonneg hE hH.le
        calc
          (n.factorial : ℝ) * |f 0| ≤ M / H * E := by
            simpa only [hBzero, zero_mul, add_zero] using hb
          _ = M * (E / H) := by ring
          _ ≤ (M + 1) * (E / H) := by nlinarith
          _ ≤ (M + 1) * S := mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (by positivity)) (by positivity)
      · exact optimized_positive_scale hM hEpos (lt_of_le_of_ne hB (Ne.symm hBzero)) hH
          (fun h hh hhH => endpoint_integral_bound hh hhH hf hderiv)
  calc
    |f 0| ≤ ((M + 1) * S) / (n.factorial : ℝ) :=
      (le_div_iff₀ hfac).mpr (by simpa only [mul_comm] using hbound)
    _ = endpointInterpolationConstant n.succ * S := by
      simp only [endpointInterpolationConstant, Nat.succ_sub_one]
      dsimp only [M]
      ring

/-- For each positive derivative order, one finite positive constant works for every
interval length, function and nonnegative bound on its highest within derivative. -/
theorem exists_endpoint_integral_interpolation (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H B : ℝ) (f : ℝ → ℝ),
      0 < H → 0 ≤ B → ContDiffOn ℝ k f (Set.Icc 0 H) →
      (∀ x ∈ Set.Icc 0 H, |iteratedDerivWithin k f (Set.Icc 0 H) x| ≤ B) →
      |f 0| ≤ C * ((∫ x in (0 : ℝ)..H, |f x|) / H +
        B ^ (1 / ((k : ℝ) + 1)) * (∫ x in (0 : ℝ)..H, |f x|) ^ ((k : ℝ) / (k + 1))) := by
  exact ⟨endpointInterpolationConstant k, endpointInterpolationConstant_pos k,
    fun _ _ _ hH hB hf hd => endpoint_integral_interpolation hk hH hB hf hd⟩

end EndpointInterpolation
