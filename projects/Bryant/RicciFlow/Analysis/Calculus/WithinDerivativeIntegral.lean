/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.WithinParameterDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Within-time derivatives inside iterated integrals -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open RicciFlow.Analysis.Calculus

namespace intervalIntegral

/-- Ordinary and within-time derivatives give the same iterated integral
on the original closed band. This requires no regularity or integrability
of the observable, and allows an arbitrary time-dependent spatial measure. -/
theorem integral_integral_derivWithin_Icc_eq
    {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s d : ℝ} (hsd : s ≤ d) (μ : ℝ → Measure X) (u : ℝ → X → V)
    (F : ℝ → X → V → ℝ) :
    (∫ t in s..d, ∫ x, F t x (derivWithin (fun r => u r x) (Icc s d) t) ∂μ t) =
      ∫ t in s..d, ∫ x, F t x (deriv (fun r => u r x) t) ∂μ t := by
  simp only [integral_of_le hsd, ← integral_Icc_eq_integral_Ioc]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [eventually_deriv_eq_derivWithin_Icc u s d] with t ht
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  rw [← ht x]

end intervalIntegral
