/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Survival factors and characteristic comparison

The weight is an explicit exponential of the integrated rate, not a supplied
solution. Its exact loss identity and variation-of-constants formula provide
the scalar part of full-trajectory survival.

The final theorem assumes the characteristic density/Jacobian derivative
identity. Constructing a geometric flow and proving that identity are separate
obligations, as are the spatial change-of-variables and measurability proofs.
-/

noncomputable section

open MeasureTheory

namespace ODE
/-- The normalized survival factor for a real time-dependent killing rate. -/
noncomputable def survivalWeight (k : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(∫ s in (0 : ℝ)..t, k s))

/-- The survival factor starts at one. -/
theorem survivalWeight_zero (k : ℝ → ℝ) : survivalWeight k 0 = 1 := by
  simp [survivalWeight]

/-- The exponential survival factor is strictly positive. -/
theorem survivalWeight_pos (k : ℝ → ℝ) (t : ℝ) : 0 < survivalWeight k t :=
  Real.exp_pos _

/-- The actual exponential factor solves the scalar killing equation. -/
theorem hasDerivAt_survivalWeight {k : ℝ → ℝ} (hk : Continuous k) (t : ℝ) :
    HasDerivAt (survivalWeight k) (-k t * survivalWeight k t) t := by
  have hi := intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable 0 t)
    hk.stronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt
  unfold survivalWeight
  simpa only [Pi.neg_apply, neg_mul, mul_neg, mul_comm] using hi.neg.exp

/-- Continuous rates give continuous survival weights. -/
theorem continuous_survivalWeight {k : ℝ → ℝ} (hk : Continuous k) :
    Continuous (survivalWeight k) :=
  continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_survivalWeight hk t).continuousAt)

/-- A nonnegative rate on a forward interval gives a weight at most one. -/
theorem survivalWeight_le_one {k : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hn : ∀ s ∈ Set.Icc 0 t, 0 ≤ k s) : survivalWeight k t ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact neg_nonpos.mpr (intervalIntegral.integral_nonneg ht hn)

/-- Nonnegative killing between two times decreases the survival weight. -/
theorem survivalWeight_antitone {k : ℝ → ℝ} (hk : Continuous k) {s t : ℝ}
    (hst : s ≤ t) (hn : ∀ u ∈ Set.Icc s t, 0 ≤ k u) :
    survivalWeight k t ≤ survivalWeight k s := by
  apply Real.exp_le_exp.mpr
  have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hk.intervalIntegrable 0 s) (hk.intervalIntegrable s t)
  have hb := intervalIntegral.integral_nonneg (μ := volume) hst hn
  linarith

/-- The exact loss equals the integrated killing rate times current survival. -/
theorem integral_rate_mul_survivalWeight {k : ℝ → ℝ}
    (hk : Continuous k) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, k s * survivalWeight k s) = 1 - survivalWeight k t := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s (_ : s ∈ Set.uIcc (0 : ℝ) t) => hasDerivAt_survivalWeight hk s)
    ((hk.neg.mul (continuous_survivalWeight hk)).intervalIntegrable 0 t)
  simp only [neg_mul, intervalIntegral.integral_neg, survivalWeight_zero] at h
  linarith


/-- Opposite rates give reciprocal survival factors. -/
theorem survivalWeight_mul_neg (k : ℝ → ℝ) (t : ℝ) :
    survivalWeight k t * survivalWeight (fun s => -k s) t = 1 := by
  simp only [survivalWeight, intervalIntegral.integral_neg, neg_neg,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Variation of constants with the explicit exponential survival factor. -/
theorem variation_of_constants_survivalWeight {k b u : ℝ → ℝ} {t : ℝ}
    (hk : Continuous k) (hb : Continuous b)
    (hu : ∀ s ∈ Set.uIcc 0 t, HasDerivAt u (-k s * u s + b s) s) :
    u t = survivalWeight k t *
      (u 0 + ∫ s in (0 : ℝ)..t, b s * survivalWeight (fun r => -k r) s) := by
  have hd (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) t) :
      HasDerivAt (fun r => u r * survivalWeight (fun v => -k v) r)
        (b s * survivalWeight (fun r => -k r) s) s := by
    have h := (hu s hs).mul (hasDerivAt_survivalWeight hk.neg s)
    rw [show (-k) = (fun r => -k r) by rfl] at h
    simp only [neg_neg] at h
    convert h using 1
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((hb.mul (continuous_survivalWeight hk.neg)).intervalIntegrable 0 t)
  simp only [survivalWeight_zero, mul_one] at hFTC
  calc
    u t = survivalWeight k t * (u t * survivalWeight (fun r => -k r) t) := by
      rw [mul_left_comm, survivalWeight_mul_neg, mul_one]
    _ = survivalWeight k t *
        (u 0 + ∫ s in (0 : ℝ)..t, b s * survivalWeight (fun r => -k r) s) := by
      congr 1
      linarith

/-- A nonnegative source dominates the homogeneous killed solution. -/
theorem survivalWeight_mul_initial_le {k b u : ℝ → ℝ} {t : ℝ}
    (hk : Continuous k) (hb : Continuous b) (ht : 0 ≤ t)
    (hu : ∀ s ∈ Set.Icc 0 t, HasDerivAt u (-k s * u s + b s) s)
    (hb0 : ∀ s ∈ Set.Icc 0 t, 0 ≤ b s) :
    survivalWeight k t * u 0 ≤ u t := by
  have hu' : ∀ s ∈ Set.uIcc 0 t, HasDerivAt u (-k s * u s + b s) s := by
    simpa only [Set.uIcc_of_le ht] using hu
  rw [variation_of_constants_survivalWeight hk hb hu']
  have hI : 0 ≤ ∫ s in (0 : ℝ)..t, b s * survivalWeight (fun r => -k r) s :=
    intervalIntegral.integral_nonneg ht (fun s hs =>
      mul_nonneg (hb0 s hs) (survivalWeight_pos _ _).le)
  nlinarith [mul_nonneg (survivalWeight_pos k t).le hI]


/-- Along a characteristic, killing at negative residual divided by density
keeps the transported initial density below the prescribed positive density. -/
theorem killed_density_le_density_of_residual
    {ρ r j : ℝ → ℝ} {t : ℝ}
    (hρ : Continuous ρ) (hr : Continuous r) (hj : Continuous j)
    (hρpos : ∀ s, 0 < ρ s) (ht : 0 ≤ t)
    (hj0 : ∀ s ∈ Set.Icc 0 t, 0 ≤ j s)
    (htransport : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt (fun v => ρ v * j v) (r s * j s) s) :
    survivalWeight (fun s => max (-r s) 0 / ρ s) t * (ρ 0 * j 0) ≤ ρ t * j t := by
  let k : ℝ → ℝ := fun s => max (-r s) 0 / ρ s
  let b : ℝ → ℝ := fun s => max (r s) 0 * j s
  have hk : Continuous k :=
    (hr.neg.max continuous_const).div hρ (fun s => ne_of_gt (hρpos s))
  have hb : Continuous b := (hr.max continuous_const).mul hj
  have hderiv (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
      HasDerivAt (fun v => ρ v * j v) (-k s * (ρ s * j s) + b s) s := by
    convert htransport s hs using 1
    dsimp [k, b]
    by_cases hr0 : 0 ≤ r s
    · rw [max_eq_right (neg_nonpos.mpr hr0), max_eq_left hr0]
      ring
    · have hrn : r s ≤ 0 := le_of_not_ge hr0
      rw [max_eq_left (neg_nonneg.mpr hrn), max_eq_right hrn]
      field_simp [ne_of_gt (hρpos s)]
      ring
  exact survivalWeight_mul_initial_le hk hb ht hderiv
    (fun s hs => mul_nonneg (le_max_right _ _) (hj0 s hs))
end ODE

