/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Gaussian.MehlerEntropyDerivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Sharp Gaussian log-Sobolev inequality for positive bounded densities -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace RicciFlow.Analysis.Gaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Sharp variance-one Gaussian logarithmic Sobolev inequality for bounded C2
densities bounded below by a positive constant. The constant is exactly 1/2. -/
theorem gaussianEntropy_le_half_fisher {h : E → ℝ} (hh : ContDiff ℝ 2 h)
    {ε B D H : ℝ} (hε : 0 < ε) (hpos : ∀ x, ε ≤ h x)
    (hB : ∀ x, ‖h x‖ ≤ B) (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ H) :
    gaussianEntropy h ≤ (1 / 2 : ℝ) * ∫ x, fisherDensity h x ∂stdGaussian E := by
  let I := ∫ x, fisherDensity h x ∂stdGaussian E
  let J (t : ℝ) := ∫ x, fisherDensity (mehler h t) x ∂stdGaussian E
  let q (t : ℝ) := gaussianEntropy (mehler h t) - (1 / 2 : ℝ) * Real.exp (-2 * t) * I
  have hq : Continuous q := (continuous_gaussianEntropy_mehler hh.continuous hB).sub
    (by fun_prop)
  have hder {t : ℝ} (ht : 0 < t) :
      HasDerivAt q (-J t + Real.exp (-2 * t) * I) t := by
    have hd := hasDerivAt_gaussianEntropy_mehler hh hε hpos hB hD hH ht
    have he := ((((hasDerivAt_id t).const_mul (-2)).exp).const_mul (1 / 2 : ℝ)).mul_const I
    have h := hd.sub he
    convert h using 1
    · funext s
      simp only [q, Pi.sub_apply, id_eq]
    · dsimp only [J, id_eq]
      ring
  have hm : MonotoneOn q (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hq.continuousOn
      (f' := fun t => -J t + Real.exp (-2 * t) * I)
    · intro t ht
      exact (hder (by simpa only [interior_Ici, mem_Ioi] using ht)).hasDerivWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := (by simpa only [interior_Ici, mem_Ioi] using ht : 0 < t).le
      have hle := (integrable_and_integral_fisher_mehler_le
        (hh.of_le (by norm_num)) hε hpos hB hD ht0).2
      change J t ≤ Real.exp (-2 * t) * I at hle
      linarith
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
  have hlim : Tendsto q atTop (𝓝 0) := by
    have h := (tendsto_gaussianEntropy_mehler_atTop hh.continuous hB).sub
      ((he2.const_mul (1 / 2 : ℝ)).mul_const I)
    simpa only [q, mul_zero, zero_mul, sub_zero] using h
  have hle : q 0 ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht)
  have hz : mehler h 0 = h := funext (mehler_zero h)
  simpa only [q, hz, mul_zero, Real.exp_zero, mul_one, sub_nonpos, I] using hle

end RicciFlow.Analysis.Gaussian
