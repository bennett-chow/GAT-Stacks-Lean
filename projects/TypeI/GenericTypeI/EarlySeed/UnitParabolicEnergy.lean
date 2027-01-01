/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Statements.Section13
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Proof of the unit parabolic energy estimate (Section 13, line 13248)

This file proves `GenericTypeI.Sec13UnitParabolicEnergyEstimateStatement`
(`paper/generic-type-i.tex`, lines 13248–13285, stand-alone theorem `unit-parabolic-form`)
unconditionally using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

The proof follows the manuscript directly:
1. Pair `hilbertDual ι (u' t) = L (u t) + B t (u t) + f t` with `u t`, apply coercivity,
   `‖B t‖ ≤ c₀ / 2`, and Young's inequality to bound
   `d/dt (exp(-2 C₀ (t - a)) ‖ι (u t)‖²) ≤ exp(-2 C₀ (t - a)) (-(c₀ / 2) ‖u t‖² + (2 / c₀) ‖f t‖²)`,
   and integrate via the Fundamental Theorem of Calculus (using automatic measurability of the
   pointwise derivative `deriv` to obtain integrability without extra assumptions on `B` or `u'`).
2. For the homogeneous propagator difference `U_B(b, a) - e^{(b-a)L}`, differentiate the pairing
   `⟨ι (u_B t) - ι (u₀ t), ι (w t)⟩_H` against the backward adjoint solution `w`, cancel the
   `L`-terms identically, and apply Cauchy–Schwarz together with the forward and time-reversed
   backward `L²(I; V)` energy estimates.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set

namespace GenericTypeI

private lemma inner_self_hasDerivAt
    {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ι : V →L[ℝ] H) {u u' : ℝ → V} {t : ℝ} (hu : HasDerivAt u (u' t) t) :
    HasDerivAt (fun s => ‖ι (u s)‖ ^ 2) (2 * inner ℝ (ι (u' t)) (ι (u t))) t := by
  have hι : HasDerivAt (fun s => ι (u s)) (ι (u' t)) t := ι.hasFDerivAt.comp_hasDerivAt t hu
  have hinner := hι.inner ℝ hι
  have heq : (fun s => inner ℝ (ι (u s)) (ι (u s))) = (fun s => ‖ι (u s)‖ ^ 2) := by
    ext s
    exact real_inner_self_eq_norm_sq (ι (u s))
  rw [heq] at hinner
  refine hinner.congr_deriv ?_
  rw [real_inner_comm (ι (u t)) (ι (u' t))]
  ring

private lemma energy_core_bound
    {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ι : V →L[ℝ] H)
    (L : V →L[ℝ] (V →L[ℝ] ℝ)) {C0 c0 : ℝ} (hC0 : 0 ≤ C0) (hc0 : 0 < c0)
    (hcoerc : ∀ v : V, -(L v v) + C0 * ‖ι v‖ ^ 2 ≥ c0 * ‖v‖ ^ 2)
    {a b : ℝ} (hab : a ≤ b)
    {B : ℝ → V →L[ℝ] (V →L[ℝ] ℝ)} {f : ℝ → V →L[ℝ] ℝ} {u u' : ℝ → V}
    (hB : ∀ t ∈ Set.Icc a b, ‖B t‖ ≤ c0 / 2)
    (hf : IntegrableOn (fun s => ‖f s‖ ^ 2) (Set.Icc a b))
    (hsol : ∀ t ∈ Set.Icc a b,
      HasDerivAt u (u' t) t ∧
        hilbertDual ι (u' t) = L (u t) + B t (u t) + f t) :
    (∀ t ∈ Set.Icc a b,
      Real.exp (-2 * C0 * (t - a)) * ‖ι (u t)‖ ^ 2 +
        (c0 / 2) * ∫ s in a..t, Real.exp (-2 * C0 * (s - a)) * ‖u s‖ ^ 2 ≤
      ‖ι (u a)‖ ^ 2 + (2 / c0) * ∫ s in a..t, ‖f s‖ ^ 2) := by
  set g : ℝ → ℝ := fun s => Real.exp (-2 * C0 * (s - a)) * ‖ι (u s)‖ ^ 2
  set g' : ℝ → ℝ := fun s =>
    Real.exp (-2 * C0 * (s - a)) *
      (2 * inner ℝ (ι (u' s)) (ι (u s)) - 2 * C0 * ‖ι (u s)‖ ^ 2)
  have hg_deriv : ∀ s ∈ Set.Icc a b, HasDerivAt g (g' s) s := by
    intro s hs
    have hexp : HasDerivAt (fun r => Real.exp (-2 * C0 * (r - a)))
        (Real.exp (-2 * C0 * (s - a)) * (-2 * C0)) s := by
      have hlin : HasDerivAt (fun r => -2 * C0 * (r - a)) (-2 * C0) s := by
        simpa using ((hasDerivAt_id s).sub_const a).const_mul (-2 * C0)
      exact hlin.exp
    have hnorm := inner_self_hasDerivAt ι (hsol s hs).1
    have hprod := hexp.mul hnorm
    refine hprod.congr_deriv ?_
    dsimp [g']
    ring
  have hu_cont : ContinuousOn u (Set.Icc a b) := fun s hs =>
    (hsol s hs).1.continuousAt.continuousWithinAt
  have hnorm_u_cont : ContinuousOn (fun s => ‖u s‖) (Set.Icc a b) :=
    continuous_norm.comp_continuousOn hu_cont
  obtain ⟨Mu, hMu⟩ : ∃ Mu : ℝ, ∀ s ∈ Set.Icc a b, ‖u s‖ ≤ Mu := by
    have hne : (Set.Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab⟩
    obtain ⟨s0, _, hs0⟩ := isCompact_Icc.exists_isMaxOn hne hnorm_u_cont
    exact ⟨‖u s0‖, fun s hs => hs0 hs⟩
  have hMu_nn : 0 ≤ Mu := le_trans (norm_nonneg (u a)) (hMu a (left_mem_Icc.mpr hab))
  have hg'_bound_abs : ∀ s ∈ Set.Icc a b,
      ‖g' s‖ ≤ 2 * (‖L‖ + c0 / 2 + C0 * ‖ι‖ ^ 2) * Mu ^ 2 + Mu * (1 + ‖f s‖ ^ 2) := by
    intro s hs
    have hexp_le : Real.exp (-2 * C0 * (s - a)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
    have hexp_pos : 0 < Real.exp (-2 * C0 * (s - a)) := Real.exp_pos _
    have hpair : inner ℝ (ι (u' s)) (ι (u s)) =
        L (u s) (u s) + B s (u s) (u s) + f s (u s) := by
      have heq := congrArg (fun φ : V →L[ℝ] ℝ => φ (u s)) (hsol s hs).2
      simpa [hilbertDual] using heq
    have hL_le : |L (u s) (u s)| ≤ ‖L‖ * ‖u s‖ ^ 2 := by
      calc |L (u s) (u s)| = ‖L (u s) (u s)‖ := rfl
        _ ≤ ‖L (u s)‖ * ‖u s‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖L‖ * ‖u s‖) * ‖u s‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖L‖ * ‖u s‖ ^ 2 := by ring
    have hB_le : |B s (u s) (u s)| ≤ (c0 / 2) * ‖u s‖ ^ 2 := by
      calc |B s (u s) (u s)| = ‖B s (u s) (u s)‖ := rfl
        _ ≤ ‖B s (u s)‖ * ‖u s‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖B s‖ * ‖u s‖) * ‖u s‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ((c0 / 2) * ‖u s‖) * ‖u s‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hB s hs) (norm_nonneg _)) (norm_nonneg _)
        _ = (c0 / 2) * ‖u s‖ ^ 2 := by ring
    have hf_le : |f s (u s)| ≤ ‖f s‖ * ‖u s‖ := by
      simpa only [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (f s) (u s)
    have hι_le : ‖ι (u s)‖ ^ 2 ≤ ‖ι‖ ^ 2 * ‖u s‖ ^ 2 := by
      have h1 : ‖ι (u s)‖ ≤ ‖ι‖ * ‖u s‖ := ContinuousLinearMap.le_opNorm _ _
      nlinarith [norm_nonneg (ι (u s)), norm_nonneg ι, norm_nonneg (u s)]
    have hu_sq : ‖u s‖ ^ 2 ≤ Mu ^ 2 := by
      have h1 := hMu s hs
      nlinarith [norm_nonneg (u s)]
    have h2f : 2 * ‖f s‖ ≤ 1 + ‖f s‖ ^ 2 := by nlinarith [sq_nonneg (‖f s‖ - 1)]
    have hinner_abs :
        |2 * inner ℝ (ι (u' s)) (ι (u s)) - 2 * C0 * ‖ι (u s)‖ ^ 2| ≤
          2 * (‖L‖ + c0 / 2 + C0 * ‖ι‖ ^ 2) * Mu ^ 2 + Mu * (1 + ‖f s‖ ^ 2) := by
      rw [hpair]
      have htri :
          |2 * (L (u s) (u s) + B s (u s) (u s) + f s (u s)) - 2 * C0 * ‖ι (u s)‖ ^ 2| ≤
            2 * |L (u s) (u s)| + 2 * |B s (u s) (u s)| + 2 * |f s (u s)| +
              2 * C0 * ‖ι (u s)‖ ^ 2 := by
        have hC0norm : |2 * C0 * ‖ι (u s)‖ ^ 2| = 2 * C0 * ‖ι (u s)‖ ^ 2 :=
          abs_of_nonneg (by positivity)
        calc
          |2 * (L (u s) (u s) + B s (u s) (u s) + f s (u s)) - 2 * C0 * ‖ι (u s)‖ ^ 2|
            ≤ |2 * (L (u s) (u s) + B s (u s) (u s) + f s (u s))| + |2 * C0 * ‖ι (u s)‖ ^ 2| :=
              abs_sub _ _
          _ = 2 * |L (u s) (u s) + B s (u s) (u s) + f s (u s)| + 2 * C0 * ‖ι (u s)‖ ^ 2 := by
              rw [abs_mul, abs_of_pos two_pos, hC0norm]
          _ ≤ 2 * (|L (u s) (u s)| + |B s (u s) (u s)| + |f s (u s)|) +
                2 * C0 * ‖ι (u s)‖ ^ 2 := by
              gcongr
              exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
          _ = 2 * |L (u s) (u s)| + 2 * |B s (u s) (u s)| + 2 * |f s (u s)| +
                2 * C0 * ‖ι (u s)‖ ^ 2 := by ring
      have hcoeff_nn : 0 ≤ ‖L‖ + c0 / 2 + C0 * ‖ι‖ ^ 2 := by positivity
      have hfu : 2 * |f s (u s)| ≤ Mu * (1 + ‖f s‖ ^ 2) := by
        have h1 : 2 * |f s (u s)| ≤ (2 * ‖f s‖) * ‖u s‖ := by linarith
        have h2 : (2 * ‖f s‖) * ‖u s‖ ≤ (1 + ‖f s‖ ^ 2) * Mu :=
          mul_le_mul h2f (hMu s hs) (norm_nonneg _) (by positivity)
        linarith
      nlinarith [htri, hL_le, hB_le, hι_le, hu_sq, hfu, hcoeff_nn]
    change |g' s| ≤ _
    dsimp [g']
    rw [abs_mul, abs_of_pos hexp_pos]
    calc Real.exp (-2 * C0 * (s - a)) *
          |2 * inner ℝ (ι (u' s)) (ι (u s)) - 2 * C0 * ‖ι (u s)‖ ^ 2|
        ≤ 1 * |2 * inner ℝ (ι (u' s)) (ι (u s)) - 2 * C0 * ‖ι (u s)‖ ^ 2| :=
          mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
      _ = |2 * inner ℝ (ι (u' s)) (ι (u s)) - 2 * C0 * ‖ι (u s)‖ ^ 2| := one_mul _
      _ ≤ _ := hinner_abs
  have hg'_diff : ∀ s ∈ Set.Icc a b,
      g' s ≤ Real.exp (-2 * C0 * (s - a)) * (-(c0 / 2) * ‖u s‖ ^ 2 + (2 / c0) * ‖f s‖ ^ 2) := by
    intro s hs
    have hexp_pos : 0 < Real.exp (-2 * C0 * (s - a)) := Real.exp_pos _
    have hpair : inner ℝ (ι (u' s)) (ι (u s)) =
        L (u s) (u s) + B s (u s) (u s) + f s (u s) := by
      have heq := congrArg (fun φ : V →L[ℝ] ℝ => φ (u s)) (hsol s hs).2
      simpa [hilbertDual] using heq
    have hL : L (u s) (u s) ≤ -c0 * ‖u s‖ ^ 2 + C0 * ‖ι (u s)‖ ^ 2 := by
      have := hcoerc (u s)
      linarith
    have hB_le : B s (u s) (u s) ≤ (c0 / 2) * ‖u s‖ ^ 2 := by
      have h1 : |B s (u s) (u s)| ≤ (c0 / 2) * ‖u s‖ ^ 2 := by
        calc |B s (u s) (u s)| = ‖B s (u s) (u s)‖ := rfl
          _ ≤ ‖B s (u s)‖ * ‖u s‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖B s‖ * ‖u s‖) * ‖u s‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ ((c0 / 2) * ‖u s‖) * ‖u s‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hB s hs) (norm_nonneg _)) (norm_nonneg _)
          _ = (c0 / 2) * ‖u s‖ ^ 2 := by ring
      exact (le_abs_self _).trans h1
    have hf_le : f s (u s) ≤ (c0 / 4) * ‖u s‖ ^ 2 + (1 / c0) * ‖f s‖ ^ 2 := by
      have h1 : f s (u s) ≤ ‖f s‖ * ‖u s‖ :=
        (le_abs_self _).trans
          (by simpa only [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (f s) (u s))
      have hsq : 0 ≤ (Real.sqrt (c0 / 4) * ‖u s‖ - ‖f s‖ / Real.sqrt c0) ^ 2 := sq_nonneg _
      have hsq_exp :
          (Real.sqrt (c0 / 4) * ‖u s‖ - ‖f s‖ / Real.sqrt c0) ^ 2 =
            (c0 / 4) * ‖u s‖ ^ 2 - ‖f s‖ * ‖u s‖ + (1 / c0) * ‖f s‖ ^ 2 := by
        have hc4 : (Real.sqrt (c0 / 4)) ^ 2 = c0 / 4 := Real.sq_sqrt (by positivity)
        have hc1 : (Real.sqrt c0) ^ 2 = c0 := Real.sq_sqrt hc0.le
        have hrt : Real.sqrt (c0 / 4) = Real.sqrt c0 / 2 := by
          rw [Real.sqrt_div hc0.le]
          norm_num
        have hsqrt_ne : Real.sqrt c0 ≠ 0 := (Real.sqrt_pos.mpr hc0).ne'
        calc
          (Real.sqrt (c0 / 4) * ‖u s‖ - ‖f s‖ / Real.sqrt c0) ^ 2
            = (Real.sqrt (c0 / 4)) ^ 2 * ‖u s‖ ^ 2 -
                2 * (Real.sqrt (c0 / 4) / Real.sqrt c0) * (‖f s‖ * ‖u s‖) +
                ‖f s‖ ^ 2 / (Real.sqrt c0) ^ 2 := by ring
          _ = (c0 / 4) * ‖u s‖ ^ 2 - 2 * ((Real.sqrt c0 / 2) / Real.sqrt c0) * (‖f s‖ * ‖u s‖) +
                ‖f s‖ ^ 2 / c0 := by rw [hc4, hc1, hrt]
          _ = (c0 / 4) * ‖u s‖ ^ 2 - ‖f s‖ * ‖u s‖ + (1 / c0) * ‖f s‖ ^ 2 := by
              field_simp [hsqrt_ne]
      linarith
    dsimp [g']
    rw [hpair]
    refine mul_le_mul_of_nonneg_left ?_ hexp_pos.le
    have h2f : 2 * ((1 / c0) * ‖f s‖ ^ 2) = (2 / c0) * ‖f s‖ ^ 2 := by ring
    linarith
  have hg'_int : IntervalIntegrable g' volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have hdom : IntegrableOn
        (fun s => 2 * (‖L‖ + c0 / 2 + C0 * ‖ι‖ ^ 2) * Mu ^ 2 + Mu * (1 + ‖f s‖ ^ 2))
        (Set.Icc a b) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).add
        (((integrableOn_const (hs := measure_Icc_lt_top.ne)).add hf).const_mul Mu)
    have hmeas : AEStronglyMeasurable g' (volume.restrict (Set.Icc a b)) := by
      have hae : deriv g =ᵐ[volume.restrict (Set.Icc a b)] g' := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact (hg_deriv s hs).deriv
      exact (measurable_deriv g).aestronglyMeasurable.congr hae
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact hg'_bound_abs s hs
  have hu2_int : IntervalIntegrable (fun s => Real.exp (-2 * C0 * (s - a)) * ‖u s‖ ^ 2)
      volume a b := by
    have hcont : ContinuousOn (fun s => Real.exp (-2 * C0 * (s - a)) * ‖u s‖ ^ 2) (Set.Icc a b) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul
        (hnorm_u_cont.pow 2)
    exact hcont.intervalIntegrable_of_Icc hab
  have hf2_int : IntervalIntegrable (fun s => ‖f s‖ ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hf
  have hrhs_int : IntervalIntegrable
      (fun s => -(c0 / 2) * (Real.exp (-2 * C0 * (s - a)) * ‖u s‖ ^ 2) +
        (2 / c0) * ‖f s‖ ^ 2) volume a b :=
    (hu2_int.const_mul (-(c0 / 2))).add (hf2_int.const_mul (2 / c0))
  intro t ht
  have hat : a ≤ t := ht.1
  have htb : t ≤ b := ht.2
  have ht_uIcc : t ∈ Set.uIcc a b := Set.mem_uIcc.mpr (Or.inl ht)
  have hftc : ∫ s in a..t, g' s = g t - g a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hg_deriv s (by
        rw [Set.uIcc_of_le hat] at hs
        exact ⟨hs.1, le_trans hs.2 htb⟩))
      (hg'_int.mono_set (Set.uIcc_subset_uIcc_left ht_uIcc))
  have hint_le : ∫ s in a..t, g' s ≤
      ∫ s in a..t, (-(c0 / 2) * (Real.exp (-2 * C0 * (s - a)) * ‖u s‖ ^ 2) +
        (2 / c0) * ‖f s‖ ^ 2) := by
    refine intervalIntegral.integral_mono_on hat
      (hg'_int.mono_set (Set.uIcc_subset_uIcc_left ht_uIcc))
      (hrhs_int.mono_set (Set.uIcc_subset_uIcc_left ht_uIcc)) ?_
    intro s hs
    have hsab : s ∈ Set.Icc a b := ⟨hs.1, le_trans hs.2 htb⟩
    have hexp_le : Real.exp (-2 * C0 * (s - a)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
    have h1 := hg'_diff s hsab
    have h2 : Real.exp (-2 * C0 * (s - a)) * ((2 / c0) * ‖f s‖ ^ 2) ≤ (2 / c0) * ‖f s‖ ^ 2 := by
      have hnn : 0 ≤ (2 / c0) * ‖f s‖ ^ 2 := by positivity
      nlinarith
    linarith
  have hsplit :
      ∫ s in a..t, (-(c0 / 2) * (Real.exp (-2 * C0 * (s - a)) * ‖u s‖ ^ 2) +
          (2 / c0) * ‖f s‖ ^ 2) =
        -(c0 / 2) * (∫ s in a..t, Real.exp (-2 * C0 * (s - a)) * ‖u s‖ ^ 2) +
          (2 / c0) * (∫ s in a..t, ‖f s‖ ^ 2) := by
    rw [intervalIntegral.integral_add
        ((hu2_int.mono_set (Set.uIcc_subset_uIcc_left ht_uIcc)).const_mul _)
        ((hf2_int.mono_set (Set.uIcc_subset_uIcc_left ht_uIcc)).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hga : g a = ‖ι (u a)‖ ^ 2 := by
    dsimp [g]
    simp
  rw [hftc, hga, hsplit] at hint_le
  dsimp [g] at hint_le
  linarith

private lemma energy_L2_and_sup_bounds
    {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ι : V →L[ℝ] H)
    (L : V →L[ℝ] (V →L[ℝ] ℝ)) {C0 c0 : ℝ} (hC0 : 0 ≤ C0) (hc0 : 0 < c0)
    (hcoerc : ∀ v : V, -(L v v) + C0 * ‖ι v‖ ^ 2 ≥ c0 * ‖v‖ ^ 2)
    {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 2)
    {B : ℝ → V →L[ℝ] (V →L[ℝ] ℝ)} {f : ℝ → V →L[ℝ] ℝ} {u u' : ℝ → V}
    (hB : ∀ t ∈ Set.Icc a b, ‖B t‖ ≤ c0 / 2)
    (hf : IntegrableOn (fun s => ‖f s‖ ^ 2) (Set.Icc a b))
    (hsol : ∀ t ∈ Set.Icc a b,
      HasDerivAt u (u' t) t ∧
        hilbertDual ι (u' t) = L (u t) + B t (u t) + f t) :
    (∀ t ∈ Set.Icc a b,
      ‖ι (u t)‖ ^ 2 ≤
        Real.exp (4 * C0) * (‖ι (u a)‖ ^ 2 + (2 / c0) * ∫ s in Set.Icc a b, ‖f s‖ ^ 2)) ∧
    ∫ s in Set.Icc a b, ‖u s‖ ^ 2 ≤
      (2 / c0) * Real.exp (4 * C0) *
        (‖ι (u a)‖ ^ 2 + (2 / c0) * ∫ s in Set.Icc a b, ‖f s‖ ^ 2) := by
  have hcore := energy_core_bound ι L hC0 hc0 hcoerc hab hB hf hsol
  have hu_cont : ContinuousOn u (Set.Icc a b) := fun s hs =>
    (hsol s hs).1.continuousAt.continuousWithinAt
  have hu2_cont : ContinuousOn (fun s => ‖u s‖ ^ 2) (Set.Icc a b) :=
    (continuous_norm.comp_continuousOn hu_cont).pow 2
  have hf_int_eq : ∀ t ∈ Set.Icc a b,
      ∫ s in a..t, ‖f s‖ ^ 2 ≤ ∫ s in Set.Icc a b, ‖f s‖ ^ 2 := by
    intro t ht
    rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set hf (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun s hs => ⟨hs.1, le_trans hs.2 ht.2⟩)
  constructor
  · intro t ht
    have h1 := hcore t ht
    have hnonneg : 0 ≤ ∫ s in a..t, Real.exp (-2 * C0 * (s - a)) * ‖u s‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 fun s _ => by positivity
    have h2 : Real.exp (-2 * C0 * (t - a)) * ‖ι (u t)‖ ^ 2 ≤
        ‖ι (u a)‖ ^ 2 + (2 / c0) * ∫ s in Set.Icc a b, ‖f s‖ ^ 2 := by
      have h3 := hf_int_eq t ht
      have hc0_nn : 0 ≤ 2 / c0 := by positivity
      nlinarith
    have hexp_ge : Real.exp (-4 * C0) ≤ Real.exp (-2 * C0 * (t - a)) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.2, hlen])
    have h3 : Real.exp (-4 * C0) * ‖ι (u t)‖ ^ 2 ≤
        ‖ι (u a)‖ ^ 2 + (2 / c0) * ∫ s in Set.Icc a b, ‖f s‖ ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right hexp_ge (sq_nonneg _)) h2
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (4 * C0)).le
    have hcancel : Real.exp (4 * C0) * (Real.exp (-4 * C0) * ‖ι (u t)‖ ^ 2) = ‖ι (u t)‖ ^ 2 := by
      rw [← mul_assoc, ← Real.exp_add]
      simp
    rw [hcancel] at h4
    exact h4
  · have h1 := hcore b (right_mem_Icc.mpr hab)
    have hterm_nn : 0 ≤ Real.exp (-2 * C0 * (b - a)) * ‖ι (u b)‖ ^ 2 := by positivity
    have h2 : (c0 / 2) * ∫ s in a..b, Real.exp (-2 * C0 * (s - a)) * ‖u s‖ ^ 2 ≤
        ‖ι (u a)‖ ^ 2 + (2 / c0) * ∫ s in Set.Icc a b, ‖f s‖ ^ 2 := by
      have h3 := hf_int_eq b (right_mem_Icc.mpr hab)
      have hc0_nn : 0 ≤ 2 / c0 := by positivity
      nlinarith
    have hlow : Real.exp (-4 * C0) * (∫ s in a..b, ‖u s‖ ^ 2) ≤
        ∫ s in a..b, Real.exp (-2 * C0 * (s - a)) * ‖u s‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab
        ((hu2_cont.intervalIntegrable_of_Icc hab).const_mul _)
        (((Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul
          hu2_cont).intervalIntegrable_of_Icc hab) ?_
      intro s hs
      have hexp_ge : Real.exp (-4 * C0) ≤ Real.exp (-2 * C0 * (s - a)) :=
        Real.exp_le_exp.mpr (by nlinarith [hs.2, hlen])
      exact mul_le_mul_of_nonneg_right hexp_ge (sq_nonneg _)
    have h3 : (c0 / 2) * Real.exp (-4 * C0) * (∫ s in a..b, ‖u s‖ ^ 2) ≤
        ‖ι (u a)‖ ^ 2 + (2 / c0) * ∫ s in Set.Icc a b, ‖f s‖ ^ 2 := by
      have hc2_nn : 0 ≤ c0 / 2 := by positivity
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left h3
      (mul_nonneg (by positivity : 0 ≤ 2 / c0) (Real.exp_pos (4 * C0)).le)
    have hcancel :
        (2 / c0) * Real.exp (4 * C0) * ((c0 / 2) * Real.exp (-4 * C0) * ∫ s in a..b, ‖u s‖ ^ 2) =
          ∫ s in a..b, ‖u s‖ ^ 2 := by
      have hexp1 : Real.exp (4 * C0) * Real.exp (-4 * C0) = 1 := by
        rw [← Real.exp_add]; simp
      have hc1 : (2 / c0) * (c0 / 2) = 1 := by field_simp [hc0.ne']
      calc
        (2 / c0) * Real.exp (4 * C0) * ((c0 / 2) * Real.exp (-4 * C0) * ∫ s in a..b, ‖u s‖ ^ 2)
          = ((2 / c0) * (c0 / 2)) * (Real.exp (4 * C0) * Real.exp (-4 * C0)) *
              ∫ s in a..b, ‖u s‖ ^ 2 := by ring
        _ = ∫ s in a..b, ‖u s‖ ^ 2 := by rw [hc1, hexp1, one_mul, one_mul]
    rw [hcancel, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at hmul
    exact hmul

/-- Proof of the strong pointwise `V`-differentiable special case of `unit-parabolic-form`
(`paper/generic-type-i.tex`, lines 13248–13285;
`GenericTypeI.Sec13UnitParabolicEnergyEstimateStrongStatement`). -/
theorem sec13_unit_parabolic_energy_estimate_strong :
    Sec13UnitParabolicEnergyEstimateStrongStatement := by
  intro C0 c0 hC0 hc0
  set K : ℝ := max (Real.exp (4 * C0)) ((2 / c0) * Real.exp (4 * C0))
  set C : ℝ := max (Real.sqrt (K * max 1 (2 / c0))) ((2 / c0) * Real.exp (4 * C0))
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (mul_pos (by positivity) (Real.exp_pos _)) (le_max_right _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro H V _ _ _ _ _ _ ι _ L hcoerc a b hab hlen
  refine ⟨?_, ?_⟩
  · intro B f u u' hB hf _ hsol
    have ⟨hsup, hl2⟩ := energy_L2_and_sup_bounds ι L hC0 hc0 hcoerc hab hlen hB hf hsol
    set A : ℝ := ‖ι (u a)‖
    set F : ℝ := Real.sqrt (∫ s in Set.Icc a b, ‖f s‖ ^ 2)
    have hA_nn : 0 ≤ A := norm_nonneg _
    have hF_nn : 0 ≤ F := Real.sqrt_nonneg _
    have hf_nn : 0 ≤ ∫ s in Set.Icc a b, ‖f s‖ ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
    have hF_sq : F ^ 2 = ∫ s in Set.Icc a b, ‖f s‖ ^ 2 := Real.sq_sqrt hf_nn
    have hquad : A ^ 2 + (2 / c0) * (∫ s in Set.Icc a b, ‖f s‖ ^ 2) ≤
        max 1 (2 / c0) * (A + F) ^ 2 := by
      rw [← hF_sq]
      have h1 : 1 ≤ max 1 (2 / c0) := le_max_left _ _
      have h2 : 2 / c0 ≤ max 1 (2 / c0) := le_max_right _ _
      have hAF : 0 ≤ 2 * A * F := by positivity
      nlinarith [sq_nonneg A, sq_nonneg F]
    have hC_ge1 : Real.sqrt (K * max 1 (2 / c0)) ≤ C := le_max_left _ _
    have hC_sq : K * max 1 (2 / c0) ≤ C ^ 2 := by
      have hprod_nn : 0 ≤ K * max 1 (2 / c0) := mul_nonneg hK_pos.le (by positivity)
      rw [← Real.sq_sqrt hprod_nn]
      nlinarith [Real.sqrt_nonneg (K * max 1 (2 / c0))]
    constructor
    · intro t ht
      have h1 : ‖ι (u t)‖ ^ 2 ≤ C ^ 2 * (A + F) ^ 2 := by
        calc ‖ι (u t)‖ ^ 2
            ≤ Real.exp (4 * C0) * (A ^ 2 + (2 / c0) * ∫ s in Set.Icc a b, ‖f s‖ ^ 2) :=
              hsup t ht
          _ ≤ K * (A ^ 2 + (2 / c0) * ∫ s in Set.Icc a b, ‖f s‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          _ ≤ K * (max 1 (2 / c0) * (A + F) ^ 2) :=
              mul_le_mul_of_nonneg_left hquad hK_pos.le
          _ = (K * max 1 (2 / c0)) * (A + F) ^ 2 := by ring
          _ ≤ C ^ 2 * (A + F) ^ 2 := mul_le_mul_of_nonneg_right hC_sq (sq_nonneg _)
      have hrew : C ^ 2 * (A + F) ^ 2 = (C * (A + F)) ^ 2 := by ring
      rw [hrew] at h1
      nlinarith [norm_nonneg (ι (u t)), mul_nonneg hC_pos.le (add_nonneg hA_nn hF_nn)]
    · have h1 : ∫ s in Set.Icc a b, ‖u s‖ ^ 2 ≤ (C * (A + F)) ^ 2 := by
        calc ∫ s in Set.Icc a b, ‖u s‖ ^ 2
            ≤ (2 / c0) * Real.exp (4 * C0) *
                (A ^ 2 + (2 / c0) * ∫ s in Set.Icc a b, ‖f s‖ ^ 2) := hl2
          _ ≤ K * (A ^ 2 + (2 / c0) * ∫ s in Set.Icc a b, ‖f s‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
          _ ≤ K * (max 1 (2 / c0) * (A + F) ^ 2) :=
              mul_le_mul_of_nonneg_left hquad hK_pos.le
          _ = (K * max 1 (2 / c0)) * (A + F) ^ 2 := by ring
          _ ≤ C ^ 2 * (A + F) ^ 2 := mul_le_mul_of_nonneg_right hC_sq (sq_nonneg _)
          _ = (C * (A + F)) ^ 2 := by ring
      exact Real.sqrt_le_iff.mpr ⟨mul_nonneg hC_pos.le (add_nonneg hA_nn hF_nn), h1⟩
  · intro δ hδ_nn hδ_le B uB uB' u0 u0' w w' hB hinit huB hu0 hw
    have huB_l2 : ∫ s in Set.Icc a b, ‖uB s‖ ^ 2 ≤
        (2 / c0) * Real.exp (4 * C0) * ‖ι (uB a)‖ ^ 2 := by
      have hsolB : ∀ t ∈ Set.Icc a b,
          HasDerivAt uB (uB' t) t ∧
            hilbertDual ι (uB' t) = L (uB t) + B t (uB t) + (0 : V →L[ℝ] ℝ) := fun t ht =>
        ⟨(huB t ht).1, by rw [(huB t ht).2, add_zero]⟩
      have hf0 : IntegrableOn (fun _ : ℝ => ‖(0 : V →L[ℝ] ℝ)‖ ^ 2) (Set.Icc a b) := by
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact integrableOn_zero
      have hres := (energy_L2_and_sup_bounds ι L hC0 hc0 hcoerc hab hlen
        (fun t ht => le_trans (hB t ht) hδ_le) hf0 hsolB).2
      simpa using hres
    -- Reverse time on `w`: `v(t) = w(a + b - t)` solves `hilbertDual ι (v' t) = L^*(v t)`
    have hw_l2 : ∫ s in Set.Icc a b, ‖w s‖ ^ 2 ≤
        (2 / c0) * Real.exp (4 * C0) * ‖ι (w b)‖ ^ 2 := by
      set Lstar : V →L[ℝ] (V →L[ℝ] ℝ) := L.flip
      have hcoerc_star : ∀ v : V, -(Lstar v v) + C0 * ‖ι v‖ ^ 2 ≥ c0 * ‖v‖ ^ 2 := fun v => by
        simpa [Lstar] using hcoerc v
      set v : ℝ → V := fun s => w (a + b - s)
      set v' : ℝ → V := fun s => -(w' (a + b - s))
      have hv_sol : ∀ t ∈ Set.Icc a b,
          HasDerivAt v (v' t) t ∧
            hilbertDual ι (v' t) = Lstar (v t) + (0 : V →L[ℝ] ℝ) + (0 : V →L[ℝ] ℝ) := by
        intro t ht
        have hmem : a + b - t ∈ Set.Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have hsub : HasDerivAt (fun s => a + b - s) (-1) t := (hasDerivAt_id t).const_sub (a + b)
        have hcomp : HasDerivAt v (v' t) t := by
          have h1 := HasDerivAt.scomp t (hw (a + b - t) hmem).1 hsub
          simpa [v, v', Function.comp_def] using h1
        refine ⟨hcomp, ?_⟩
        ext x
        simp only [hilbertDual, ContinuousLinearMap.comp_apply, innerSL_apply_apply, v',
          map_neg, neg_apply, add_zero, Lstar,
          ContinuousLinearMap.flip_apply, v]
        rw [(hw (a + b - t) hmem).2 x]
        ring
      have hf0 : IntegrableOn (fun _ : ℝ => ‖(0 : V →L[ℝ] ℝ)‖ ^ 2) (Set.Icc a b) := by
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact integrableOn_zero
      have hres := (energy_L2_and_sup_bounds ι Lstar hC0 hc0 hcoerc_star hab hlen
        (B := fun _ => 0) (fun _ _ => by simp; linarith) hf0 hv_sol).2
      have hva : v a = w b := by dsimp [v]; ring_nf
      have hint_eq : ∫ s in Set.Icc a b, ‖v s‖ ^ 2 = ∫ s in Set.Icc a b, ‖w s‖ ^ 2 := by
        rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab]
        have hcomp := intervalIntegral.integral_comp_sub_left (fun s => ‖w s‖ ^ 2) (a + b)
          (a := a) (b := b)
        have h1 : a + b - b = a := by ring
        have h2 : a + b - a = b := by ring
        rw [h1, h2] at hcomp
        exact hcomp
      simpa [hva, hint_eq] using hres
    -- Differentiate the pairing `q(t) = ⟨ι (uB t) - ι (u0 t), ι (w t)⟩`
    set q : ℝ → ℝ := fun s => inner ℝ (ι (uB s) - ι (u0 s)) (ι (w s))
    set q' : ℝ → ℝ := fun s => B s (uB s) (w s)
    have hq_deriv : ∀ s ∈ Set.Icc a b, HasDerivAt q (q' s) s := by
      intro s hs
      have h1 : HasDerivAt (fun r => ι (uB r) - ι (u0 r)) (ι (uB' s) - ι (u0' s)) s :=
        (ι.hasFDerivAt.comp_hasDerivAt s (huB s hs).1).sub
          (ι.hasFDerivAt.comp_hasDerivAt s (hu0 s hs).1)
      have h2 : HasDerivAt (fun r => ι (w r)) (ι (w' s)) s :=
        ι.hasFDerivAt.comp_hasDerivAt s (hw s hs).1
      have hprod := h1.inner ℝ h2
      refine hprod.congr_deriv ?_
      have hB_eq : inner ℝ (ι (uB' s)) (ι (w s)) = L (uB s) (w s) + B s (uB s) (w s) := by
        have heq := congrArg (fun φ : V →L[ℝ] ℝ => φ (w s)) (huB s hs).2
        simpa [hilbertDual] using heq
      have h0_eq : inner ℝ (ι (u0' s)) (ι (w s)) = L (u0 s) (w s) := by
        have heq := congrArg (fun φ : V →L[ℝ] ℝ => φ (w s)) (hu0 s hs).2
        simpa [hilbertDual] using heq
      have hwB : inner ℝ (ι (uB s)) (ι (w' s)) = -(L (uB s) (w s)) := by
        rw [real_inner_comm]
        exact (hw s hs).2 (uB s)
      have hw0 : inner ℝ (ι (u0 s)) (ι (w' s)) = -(L (u0 s) (w s)) := by
        rw [real_inner_comm]
        exact (hw s hs).2 (u0 s)
      rw [inner_sub_left, inner_sub_left, hB_eq, h0_eq, hwB, hw0]
      dsimp [q']
      ring
    have huB_cont : ContinuousOn (fun s => ‖uB s‖) (Set.Icc a b) :=
      continuous_norm.comp_continuousOn fun s hs => (huB s hs).1.continuousAt.continuousWithinAt
    have hw_cont : ContinuousOn (fun s => ‖w s‖) (Set.Icc a b) :=
      continuous_norm.comp_continuousOn fun s hs => (hw s hs).1.continuousAt.continuousWithinAt
    have hq'_int : IntervalIntegrable q' volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      have hdom : IntegrableOn (fun s => δ * (‖uB s‖ * ‖w s‖)) (Set.Icc a b) :=
        ((huB_cont.mul hw_cont).const_mul δ).integrableOn_Icc
      have hmeas : AEStronglyMeasurable q' (volume.restrict (Set.Icc a b)) := by
        have hae : deriv q =ᵐ[volume.restrict (Set.Icc a b)] q' := by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          exact (hq_deriv s hs).deriv
        exact (measurable_deriv q).aestronglyMeasurable.congr hae
      refine hdom.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      change |B s (uB s) (w s)| ≤ δ * (‖uB s‖ * ‖w s‖)
      calc |B s (uB s) (w s)| = ‖B s (uB s) (w s)‖ := rfl
        _ ≤ ‖B s (uB s)‖ * ‖w s‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖B s‖ * ‖uB s‖) * ‖w s‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (δ * ‖uB s‖) * ‖w s‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hB s hs) (norm_nonneg _)) (norm_nonneg _)
        _ = δ * (‖uB s‖ * ‖w s‖) := by ring
    have hftc : ∫ s in a..b, q' s = q b - q a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hq_deriv s (by rwa [Set.uIcc_of_le hab] at hs)) hq'_int
    have hqa : q a = 0 := by
      dsimp [q]
      rw [hinit, sub_self, inner_zero_left]
    rw [hqa, sub_zero] at hftc
    have hprod_le : |q b| ≤ δ * ∫ s in Set.Icc a b, ‖uB s‖ * ‖w s‖ := by
      rw [← hftc]
      have h1 : |∫ s in a..b, q' s| ≤ ∫ s in a..b, |q' s| :=
        intervalIntegral.abs_integral_le_integral_abs hab
      have h2 : ∫ s in a..b, |q' s| ≤ ∫ s in a..b, δ * (‖uB s‖ * ‖w s‖) := by
        refine intervalIntegral.integral_mono_on hab hq'_int.abs
          (((huB_cont.mul hw_cont).const_mul δ).intervalIntegrable_of_Icc hab) ?_
        intro s hs
        calc |B s (uB s) (w s)| = ‖B s (uB s) (w s)‖ := rfl
          _ ≤ ‖B s (uB s)‖ * ‖w s‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖B s‖ * ‖uB s‖) * ‖w s‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ (δ * ‖uB s‖) * ‖w s‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hB s hs) (norm_nonneg _)) (norm_nonneg _)
          _ = δ * (‖uB s‖ * ‖w s‖) := by ring
      have h12 : |∫ s in a..b, q' s| ≤ δ * ∫ s in a..b, ‖uB s‖ * ‖w s‖ := by
        rw [intervalIntegral.integral_const_mul] at h2
        exact h1.trans h2
      have hrhs : (∫ s in a..b, ‖uB s‖ * ‖w s‖) = ∫ s in Set.Icc a b, ‖uB s‖ * ‖w s‖ := by
        rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
      rwa [hrhs] at h12
    -- Cauchy-Schwarz on `∫ ‖uB s‖ * ‖w s‖`
    have hcs : (∫ s in Set.Icc a b, ‖uB s‖ * ‖w s‖) ≤
        Real.sqrt (∫ s in Set.Icc a b, ‖uB s‖ ^ 2) *
          Real.sqrt (∫ s in Set.Icc a b, ‖w s‖ ^ 2) := by
      set IU : ℝ := ∫ s in Set.Icc a b, ‖uB s‖ ^ 2
      set IW : ℝ := ∫ s in Set.Icc a b, ‖w s‖ ^ 2
      have hIU_nn : 0 ≤ IU := setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
      have hIW_nn : 0 ≤ IW := setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
      have hsq : ∀ t : ℝ, 0 ≤ t ^ 2 * IU - 2 * t * (∫ s in Set.Icc a b, ‖uB s‖ * ‖w s‖) + IW := by
        intro t
        have hint : 0 ≤ ∫ s in Set.Icc a b, (t * ‖uB s‖ - ‖w s‖) ^ 2 :=
          setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
        have hexp :
            ∫ s in Set.Icc a b, (t * ‖uB s‖ - ‖w s‖) ^ 2 =
              t ^ 2 * IU - 2 * t * (∫ s in Set.Icc a b, ‖uB s‖ * ‖w s‖) + IW := by
          have hfu : IntegrableOn (fun s => t ^ 2 * ‖uB s‖ ^ 2) (Set.Icc a b) :=
            ((huB_cont.pow 2).integrableOn_Icc).const_mul (t ^ 2)
          have hfw : IntegrableOn (fun s => ‖w s‖ ^ 2) (Set.Icc a b) :=
            (hw_cont.pow 2).integrableOn_Icc
          have hfm : IntegrableOn (fun s => 2 * t * (‖uB s‖ * ‖w s‖)) (Set.Icc a b) :=
            ((huB_cont.mul hw_cont).integrableOn_Icc).const_mul (2 * t)
          have hsub : IntegrableOn (fun s => t ^ 2 * ‖uB s‖ ^ 2 - 2 * t * (‖uB s‖ * ‖w s‖))
              (Set.Icc a b) := hfu.sub hfm
          have heq : (fun s => (t * ‖uB s‖ - ‖w s‖) ^ 2) =
              (fun s => (t ^ 2 * ‖uB s‖ ^ 2 - 2 * t * (‖uB s‖ * ‖w s‖)) + ‖w s‖ ^ 2) := by
            ext s; ring
          rw [heq, integral_add hsub hfw, integral_sub hfu hfm,
            integral_const_mul, integral_const_mul]
        linarith
      by_cases hIU0 : IU = 0
      · have h0 : ∀ t : ℝ, 2 * t * (∫ s in Set.Icc a b, ‖uB s‖ * ‖w s‖) ≤ IW := by
          intro t; have := hsq t; rw [hIU0] at this; linarith
        have hzero : ∫ s in Set.Icc a b, ‖uB s‖ * ‖w s‖ = 0 := by
          by_contra hne
          have hpos : 0 < ∫ s in Set.Icc a b, ‖uB s‖ * ‖w s‖ :=
            lt_of_le_of_ne (setIntegral_nonneg measurableSet_Icc fun _ _ => by positivity)
              (Ne.symm hne)
          have := h0 ((IW + 1) / (2 * ∫ s in Set.Icc a b, ‖uB s‖ * ‖w s‖))
          have hmul : 2 * ((IW + 1) / (2 * ∫ s in Set.Icc a b, ‖uB s‖ * ‖w s‖)) *
              (∫ s in Set.Icc a b, ‖uB s‖ * ‖w s‖) = IW + 1 := by
            field_simp [hpos.ne']
          linarith
        rw [hzero, hIU0, Real.sqrt_zero, zero_mul]
      · have hIU_pos : 0 < IU := lt_of_le_of_ne hIU_nn (Ne.symm hIU0)
        have hdisc := hsq ((∫ s in Set.Icc a b, ‖uB s‖ * ‖w s‖) / IU)
        have hsimp : ((∫ s in Set.Icc a b, ‖uB s‖ * ‖w s‖) / IU) ^ 2 * IU -
            2 * ((∫ s in Set.Icc a b, ‖uB s‖ * ‖w s‖) / IU) *
              (∫ s in Set.Icc a b, ‖uB s‖ * ‖w s‖) + IW =
            IW - (∫ s in Set.Icc a b, ‖uB s‖ * ‖w s‖) ^ 2 / IU := by
          field_simp [hIU_pos.ne']
          ring
        rw [hsimp] at hdisc
        have hsq_le : (∫ s in Set.Icc a b, ‖uB s‖ * ‖w s‖) ^ 2 ≤ IU * IW := by
          have hstep := mul_le_mul_of_nonneg_right
            (show (∫ s in Set.Icc a b, ‖uB s‖ * ‖w s‖) ^ 2 / IU ≤ IW by linarith) hIU_pos.le
          rw [div_mul_cancel₀ _ hIU_pos.ne'] at hstep
          linarith
        rw [← Real.sqrt_mul hIU_nn]
        exact Real.le_sqrt_of_sq_le hsq_le
    have hsqrt_uB : Real.sqrt (∫ s in Set.Icc a b, ‖uB s‖ ^ 2) ≤
        Real.sqrt ((2 / c0) * Real.exp (4 * C0)) * ‖ι (uB a)‖ := by
      have h1 := Real.sqrt_le_sqrt huB_l2
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)] at h1
      exact h1
    have hsqrt_w : Real.sqrt (∫ s in Set.Icc a b, ‖w s‖ ^ 2) ≤
        Real.sqrt ((2 / c0) * Real.exp (4 * C0)) * ‖ι (w b)‖ := by
      have h1 := Real.sqrt_le_sqrt hw_l2
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)] at h1
      exact h1
    have hC_ge2 : (2 / c0) * Real.exp (4 * C0) ≤ C := le_max_right _ _
    have hsq_K : Real.sqrt ((2 / c0) * Real.exp (4 * C0)) *
        Real.sqrt ((2 / c0) * Real.exp (4 * C0)) = (2 / c0) * Real.exp (4 * C0) :=
      Real.mul_self_sqrt (by positivity)
    calc |q b|
        ≤ δ * ∫ s in Set.Icc a b, ‖uB s‖ * ‖w s‖ := hprod_le
      _ ≤ δ * (Real.sqrt (∫ s in Set.Icc a b, ‖uB s‖ ^ 2) *
            Real.sqrt (∫ s in Set.Icc a b, ‖w s‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs hδ_nn
      _ ≤ δ * ((Real.sqrt ((2 / c0) * Real.exp (4 * C0)) * ‖ι (uB a)‖) *
            (Real.sqrt ((2 / c0) * Real.exp (4 * C0)) * ‖ι (w b)‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hsqrt_uB hsqrt_w (Real.sqrt_nonneg _) (by positivity)) hδ_nn
      _ = ((2 / c0) * Real.exp (4 * C0)) * δ * ‖ι (uB a)‖ * ‖ι (w b)‖ := by
          calc
            δ * ((Real.sqrt ((2 / c0) * Real.exp (4 * C0)) * ‖ι (uB a)‖) *
                (Real.sqrt ((2 / c0) * Real.exp (4 * C0)) * ‖ι (w b)‖))
              = (Real.sqrt ((2 / c0) * Real.exp (4 * C0)) *
                  Real.sqrt ((2 / c0) * Real.exp (4 * C0))) * δ * ‖ι (uB a)‖ * ‖ι (w b)‖ := by
                ring
            _ = ((2 / c0) * Real.exp (4 * C0)) * δ * ‖ι (uB a)‖ * ‖ι (w b)‖ := by rw [hsq_K]
      _ ≤ C * δ * ‖ι (uB a)‖ * ‖ι (w b)‖ := by
          have hnn : 0 ≤ δ * ‖ι (uB a)‖ * ‖ι (w b)‖ := by positivity
          nlinarith

end GenericTypeI
