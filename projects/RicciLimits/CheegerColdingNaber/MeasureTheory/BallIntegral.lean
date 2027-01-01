/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Ball exhaustion for lower integrals

These general foundations support the CFSZ compact-core transport and curvature-energy
arguments. No differential-geometric conclusion is asserted here.
-/

open Set Metric
open scoped ENNReal NNReal

namespace MeasureTheory

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The lower integral is the supremum of the integrals on natural-radius balls.
No measurability assumption on the integrand or compatibility between the two
structures is needed for this identity for the lower integral. -/
theorem lintegral_eq_iSup_lintegral_ball_nat (μ : Measure X) (f : X → ℝ≥0∞) (p : X) :
    ∫⁻ x, f x ∂μ = ⨆ n : ℕ, ∫⁻ x in ball p n, f x ∂μ := by
  have hm : Monotone (fun n : ℕ => ball p (n : ℝ)) :=
    fun _ _ h => ball_subset_ball (by exact_mod_cast h)
  simpa only [iUnion_ball_nat, Measure.restrict_univ] using
    (setLIntegral_iUnion_of_directed (μ := μ) f (directed_of_isDirected_le hm))

/-- A uniform finite bound on all natural-radius ball integrals gives finite total
lower integral. In the curvature application, the uniform bound is obtained by
rescaling the four-dimensional local curvature estimate. -/
theorem lintegral_lt_top_of_uniform_ball_bound (μ : Measure X) (f : X → ℝ≥0∞)
    (p : X) (C : ℝ≥0) (hbound : ∀ n : ℕ, ∫⁻ x in ball p n, f x ∂μ ≤ C) :
    ∫⁻ x, f x ∂μ < ∞ := by
  rw [lintegral_eq_iSup_lintegral_ball_nat μ f p]
  exact (iSup_le hbound).trans_lt ENNReal.coe_lt_top

end MeasureTheory
