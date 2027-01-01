/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! An explicit decreasing annular Poisson subsolution profile. -/
noncomputable section
open Set
open scoped ContDiff
namespace DifferentialGeometry.Analysis

/-- The exponential profile normalized to one at radius one and zero at radius R. -/
def annularExponentialProfile (A R t : ℝ) : ℝ :=
  (Real.exp (-A * t) - Real.exp (-A * R)) / (Real.exp (-A) - Real.exp (-A * R))

private theorem profile_deriv (A R t : ℝ) :
    deriv (annularExponentialProfile A R) t =
      (-A * Real.exp (-A * t)) / (Real.exp (-A) - Real.exp (-A * R)) := by
  have hd := (((Real.hasDerivAt_exp (-A * t)).comp t
    ((hasDerivAt_id t).const_mul (-A))).sub_const (Real.exp (-A * R))).div_const
      (Real.exp (-A) - Real.exp (-A * R))
  change deriv (fun s => (Real.exp (-A * s) - Real.exp (-A * R)) /
    (Real.exp (-A) - Real.exp (-A * R))) t = _
  simpa only [Function.comp_def, id_eq, mul_one, mul_comm] using hd.deriv

private theorem profile_deriv2 (A R t : ℝ) :
    deriv (deriv (annularExponentialProfile A R)) t =
      (A ^ 2 * Real.exp (-A * t)) / (Real.exp (-A) - Real.exp (-A * R)) := by
  have heq : deriv (annularExponentialProfile A R) = fun s =>
      (-A * Real.exp (-A * s)) / (Real.exp (-A) - Real.exp (-A * R)) :=
    funext (profile_deriv A R)
  rw [heq]
  have hd := ((((Real.hasDerivAt_exp (-A * t)).comp t
    ((hasDerivAt_id t).const_mul (-A))).const_mul (-A))).div_const
      (Real.exp (-A) - Real.exp (-A * R))
  convert hd.deriv using 1
  · simp only [Function.comp_def]
  · ring

/-- With A=3m+1, the actual normalized exponential is a positive-forcing
subsolution for every radial Laplacian coefficient at most 3m on [1,R]. -/
theorem annular_exponential_profile_properties {m R : ℝ} (hm : 0 ≤ m) (hR : 1 < R) :
    let A := 3 * m + 1
    let Φ := annularExponentialProfile A R
    let δ := A * Real.exp (-A * R) / (Real.exp (-A) - Real.exp (-A * R))
    0 < δ ∧ ContDiff ℝ ∞ Φ ∧ Antitone Φ ∧ Φ 1 = 1 ∧ Φ R = 0 ∧
      (∀ r ∈ Icc 1 R, Φ r ∈ Icc 0 1) ∧
      ∀ r ∈ Icc 1 R, ∀ c : ℝ, c ≤ 3 * m →
        δ ≤ deriv Φ r * c + deriv (deriv Φ) r := by
  let A := 3 * m + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hden : 0 < Real.exp (-A) - Real.exp (-A * R) := by
    apply sub_pos.mpr
    apply Real.exp_lt_exp.mpr
    nlinarith
  have hmono : Antitone (annularExponentialProfile A R) := by
    intro s t hst
    apply div_le_div_of_nonneg_right _ hden.le
    apply sub_le_sub_right
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left hst (neg_nonpos.mpr hA.le)
  have hone : annularExponentialProfile A R 1 = 1 := by
    simp only [annularExponentialProfile, mul_one, div_self hden.ne']
  have hzero : annularExponentialProfile A R R = 0 := by
    simp only [annularExponentialProfile, sub_self, zero_div]
  refine ⟨div_pos (mul_pos hA (Real.exp_pos _)) hden, ?_, hmono, hone, hzero, ?_, ?_⟩
  · exact ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub
      contDiff_const).div_const _
  · intro r hr
    exact ⟨by simpa only [hzero] using hmono hr.2,
      by simpa only [hone] using hmono hr.1⟩
  · intro r hr c hc
    change _ ≤ deriv (annularExponentialProfile A R) r * c +
      deriv (deriv (annularExponentialProfile A R)) r
    rw [profile_deriv, profile_deriv2]
    have hcoeff : A ≤ A ^ 2 - A * c := by
      have hAc := mul_le_mul_of_nonneg_left hc hA.le
      dsimp only [A] at *
      nlinarith
    have he : Real.exp (-A * R) ≤ Real.exp (-A * r) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hr.2 (neg_nonpos.mpr hA.le))
    have hh := (mul_le_mul_of_nonneg_left he hA.le).trans
      (mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le)
    have hdiv := div_le_div_of_nonneg_right hh hden.le
    convert hdiv using 1
    ring
end DifferentialGeometry.Analysis
