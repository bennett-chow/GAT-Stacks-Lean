/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The manuscript's smooth convex logarithmic cutoff

The primitive of the actual smooth transition constructs the convex profile.
Its normalized translate has the exact 1/m derivative bound and tends to one
at each fixed logarithmic potential value. No geometric cutoff is assumed.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace DifferentialGeometry.Analysis.ConvexLogCutoff

/-- Canonical convex primitive, zero on the negative half-line. -/
def rho (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, Real.smoothTransition t

/-- The literal manuscript cutoff with m = k+1. -/
def cutoff (k : ℕ) (ell : ℝ) : ℝ :=
  rho (ell + ((k : ℝ) + 1)) / ((k : ℝ) + 1)

private theorem transition_continuous : Continuous Real.smoothTransition :=
  (Real.smoothTransition.contDiff (n := 0)).continuous

private theorem rho_hasDerivAt (s : ℝ) : HasDerivAt rho (Real.smoothTransition s) s :=
  intervalIntegral.integral_hasDerivAt_right
    (transition_continuous.intervalIntegrable _ _)
    transition_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    transition_continuous.continuousAt

private theorem rho_deriv : deriv rho = Real.smoothTransition :=
  funext (fun s => (rho_hasDerivAt s).deriv)

private theorem rho_smooth : ContDiff ℝ ∞ rho :=
  contDiff_infty_iff_deriv.mpr ⟨fun s => (rho_hasDerivAt s).differentiableAt,
    rho_deriv.symm ▸ Real.smoothTransition.contDiff⟩

private theorem rho_zero {s : ℝ} (hs : s ≤ 0) : rho s = 0 := by
  calc
    rho s = ∫ _t in (0 : ℝ)..s, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_ge hs] at ht
      exact Real.smoothTransition.zero_of_nonpos ht.2
    _ = 0 := by simp only [intervalIntegral.integral_zero]

private theorem rho_bounds {s : ℝ} (hs : 0 ≤ s) : rho s ∈ Icc (0 : ℝ) s := by
  refine ⟨intervalIntegral.integral_nonneg_of_forall hs Real.smoothTransition.nonneg, ?_⟩
  have h := intervalIntegral.integral_mono_on (μ := volume) hs
    (transition_continuous.intervalIntegrable 0 s)
    (continuous_const.intervalIntegrable 0 s)
    (fun t _ => Real.smoothTransition.le_one t)
  change (∫ t in (0 : ℝ)..s, Real.smoothTransition t) ≤ s
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using h

private theorem rho_linear {s : ℝ} (hs : 1 ≤ s) : rho s = s - (1 - rho 1) := by
  have hi : (∫ t in (1 : ℝ)..s, Real.smoothTransition t) = s - 1 := by
    calc
      _ = ∫ _t in (1 : ℝ)..s, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hs] at ht
        exact Real.smoothTransition.one_of_one_le ht.1
      _ = s - 1 := by simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (transition_continuous.intervalIntegrable (0 : ℝ) 1)
    (transition_continuous.intervalIntegrable (1 : ℝ) s)
  change rho 1 + (∫ t in (1 : ℝ)..s, Real.smoothTransition t) = rho s at hadd
  rw [hi] at hadd
  linarith

/-- Constructed smooth convex profile with bounded first derivative, nonnegative
second derivative and the exact linear tail used in the manuscript. -/
theorem rho_spec :
    ContDiff ℝ ∞ rho ∧ ConvexOn ℝ univ rho ∧
    (∀ s : ℝ, s ≤ 0 → rho s = 0) ∧
    (∀ s : ℝ, deriv rho s = Real.smoothTransition s) ∧
    (∀ s : ℝ, deriv rho s ∈ Icc (0 : ℝ) 1) ∧
    (∀ s : ℝ, 0 ≤ deriv (deriv rho) s) ∧
    ∃ c₀ : ℝ, c₀ ∈ Icc (0 : ℝ) 1 ∧ ∀ s : ℝ, 1 ≤ s → rho s = s - c₀ := by
  have hmono : Monotone (deriv rho) := rho_deriv.symm ▸ Real.smoothTransition.monotone
  refine ⟨rho_smooth, hmono.convexOn_univ_of_deriv
    (fun s => (rho_hasDerivAt s).differentiableAt), fun _ => rho_zero,
    fun s => congrFun rho_deriv s, ?_, fun _ => hmono.deriv_nonneg, 1 - rho 1, ?_,
    fun _ => rho_linear⟩
  · intro s
    rw [rho_deriv]
    exact ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  · have h := rho_bounds (s := 1) zero_le_one
    constructor <;> linarith [h.1, h.2]

private theorem cutoff_hasDerivAt (k : ℕ) (ell : ℝ) : HasDerivAt (cutoff k)
    (Real.smoothTransition (ell + ((k : ℝ) + 1)) / ((k : ℝ) + 1)) ell := by
  convert! ((rho_hasDerivAt (ell + ((k : ℝ) + 1))).comp ell
    ((hasDerivAt_id ell).add_const ((k : ℝ) + 1))).div_const ((k : ℝ) + 1) using 1
  simp only [mul_one]

/-- Exact bounds, support threshold and derivative signs of the normalized
convex translate, with no singular division at k=0. -/
theorem cutoff_spec (k : ℕ) :
    ContDiff ℝ ∞ (cutoff k) ∧
    (∀ ell : ℝ, ell ≤ -((k : ℝ) + 1) → cutoff k ell = 0) ∧
    (∀ ell : ℝ, ell ≤ 0 → cutoff k ell ∈ Icc (0 : ℝ) 1) ∧
    (∀ ell : ℝ, deriv (cutoff k) ell =
      Real.smoothTransition (ell + ((k : ℝ) + 1)) / ((k : ℝ) + 1)) ∧
    (∀ ell : ℝ, deriv (cutoff k) ell ∈ Icc (0 : ℝ) (1 / ((k : ℝ) + 1))) ∧
    (∀ ell : ℝ, 0 ≤ deriv (deriv (cutoff k)) ell) := by
  have hm : 0 < (k : ℝ) + 1 := by positivity
  have hd (ell : ℝ) := (cutoff_hasDerivAt k ell).deriv
  refine ⟨(rho_smooth.comp (contDiff_id.add contDiff_const)).div_const _, ?_, ?_, hd, ?_, ?_⟩
  · intro ell hell
    exact (congrArg (fun z => z / ((k : ℝ) + 1)) (rho_zero (by linarith))).trans
      (zero_div _)
  · intro ell hell
    by_cases hneg : ell + ((k : ℝ) + 1) ≤ 0
    · simp only [cutoff, rho_zero hneg, zero_div]
      exact ⟨le_rfl, zero_le_one⟩
    · have h := rho_bounds (le_of_lt (lt_of_not_ge hneg))
      refine ⟨div_nonneg h.1 hm.le, ?_⟩
      apply (div_le_one hm).mpr
      exact h.2.trans (by linarith)
  · intro ell
    rw [hd]
    exact ⟨div_nonneg (Real.smoothTransition.nonneg _) hm.le,
      div_le_div_of_nonneg_right (Real.smoothTransition.le_one _) hm.le⟩
  · have hmono : Monotone (deriv (cutoff k)) := by
      intro a b hab
      rw [hd, hd]
      exact div_le_div_of_nonneg_right
        (Real.smoothTransition.monotone (add_le_add hab le_rfl)) hm.le
    exact fun _ => hmono.deriv_nonneg

/-- Each fixed logarithmic potential sees the normalized profile tend to one. -/
theorem tendsto_cutoff (ell : ℝ) :
    Tendsto (fun k => cutoff k ell) atTop (𝓝 1) := by
  let c₀ := 1 - rho 1
  have hlim : Tendsto (fun k : ℕ => 1 + (ell - c₀) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
    simpa only [mul_one_div, mul_zero, add_zero] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (ell - c₀)).const_add 1
  apply hlim.congr'
  obtain ⟨N, hN⟩ := exists_nat_ge (1 - ell)
  filter_upwards [eventually_ge_atTop N] with k hk
  have hNk : (N : ℝ) ≤ k := by exact_mod_cast hk
  have ht : 1 ≤ ell + ((k : ℝ) + 1) := by linarith
  have hm : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [cutoff, rho_linear ht]
  dsimp only [c₀]
  field_simp
  ring

end DifferentialGeometry.Analysis.ConvexLogCutoff
