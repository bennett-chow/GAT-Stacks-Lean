/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Gaussian.MehlerEnergy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Probability.Moments.Variance

/-! # Gaussian Poincare from explicit Mehler evolution -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter InnerProductSpace Set
open scoped Topology RealInnerProductSpace NNReal ENNReal
namespace RicciFlow.Analysis.Gaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Sharp variance-one Gaussian Poincare for C2 functions with bounded
value, first derivative and second derivative. The sign of the test is arbitrary. -/
theorem gaussian_variance_le_integral_fderiv_sq_of_bounds {h : E → ℝ} (hh : ContDiff ℝ 2 h)
    {B D H : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ H) :
    variance h (stdGaussian E) ≤ ∫ x, ‖fderiv ℝ h x‖ ^ 2 ∂stdGaussian E := by
  let I := ∫ x, ‖fderiv ℝ h x‖ ^ 2 ∂stdGaussian E
  let J (t : ℝ) := ∫ x, ‖fderiv ℝ (mehler h t) x‖ ^ 2 ∂stdGaussian E
  let q (t : ℝ) := (∫ x, mehler h t x ^ 2 ∂stdGaussian E) - Real.exp (-2 * t) * I
  have hq : Continuous q := (continuous_integral_comp_mehler hh.continuous hB
    (continuous_id.pow 2)).sub (by fun_prop)
  have hder {t : ℝ} (ht : 0 < t) :
      HasDerivAt q (-2 * J t + 2 * Real.exp (-2 * t) * I) t := by
    have hd := hasDerivAt_integral_sq_mehler hh hB hD hH ht
    have he := ((((hasDerivAt_id t).const_mul (-2)).exp).mul_const I)
    have h := hd.sub he
    convert h using 1
    · funext s
      simp only [q, Pi.sub_apply, id_eq]
    · dsimp only [J, id_eq]
      ring
  have hm : MonotoneOn q (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hq.continuousOn
      (f' := fun t => -2 * J t + 2 * Real.exp (-2 * t) * I)
    · intro t ht
      exact (hder (by simpa only [interior_Ici, mem_Ioi] using ht)).hasDerivWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := (by simpa only [interior_Ici, mem_Ioi] using ht : 0 < t).le
      have hle := (integrable_and_integral_gradient_sq_mehler_le
        (hh.of_le (by norm_num)) hB hD ht0).2
      change J t ≤ Real.exp (-2 * t) * I at hle
      linarith only [hle]
  have he : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have he2 : Tendsto (fun t : ℝ => Real.exp (-2 * t)) atTop (𝓝 0) := by
    have hsq := he.pow 2
    convert hsq using 1
    · ext t
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    · simp
  have hlim : Tendsto q atTop (𝓝 ((∫ x, h x ∂stdGaussian E) ^ 2)) := by
    have hl := (tendsto_integral_comp_mehler_atTop hh.continuous hB
      (continuous_id.pow 2)).sub (he2.mul_const I)
    simpa only [q, Pi.pow_apply, id_eq, zero_mul, sub_zero] using hl
  have hle : q 0 ≤ (∫ x, h x ∂stdGaussian E) ^ 2 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht)
  have hz : mehler h 0 = h := funext (mehler_zero h)
  have hL : MemLp h 2 (stdGaussian E) :=
    MemLp.of_bound hh.continuous.aestronglyMeasurable B (Eventually.of_forall hB)
  rw [variance_eq_sub hL]
  simp only [q, hz, mul_zero, Real.exp_zero, one_mul] at hle
  change (∫ x, h x ^ 2 ∂stdGaussian E) - (∫ x, h x ∂stdGaussian E) ^ 2 ≤ I
  linarith only [hle]


/-- Sharp Gaussian Poincare for compactly supported C2 tests of either sign. -/
theorem gaussian_variance_le_integral_fderiv_sq {w : E → ℝ} (hw : ContDiff ℝ 2 w)
    (hc : HasCompactSupport w) :
    variance w (stdGaussian E) ≤ ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂stdGaussian E := by
  obtain ⟨B, hB⟩ := hw.continuous.bounded_above_of_compact_support hc
  obtain ⟨D, hD⟩ := (hw.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hc.fderiv ℝ)
  have hF2 := (hw.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by simp)
  obtain ⟨H, hH⟩ := hF2.bounded_above_of_compact_support ((hc.fderiv ℝ).fderiv ℝ)
  exact gaussian_variance_le_integral_fderiv_sq_of_bounds hw hB hD hH


end RicciFlow.Analysis.Gaussian
