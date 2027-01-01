/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.LocalizedSlopeGluingEnergy
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import CheegerColdingNaber.MeasureTheory.PointwiseLipschitzEnergy
import CheegerColdingNaber.Topology.MetricSpace.LipschitzProduct
import CheegerColdingNaber.Analysis.Integration.WeightedIntegralGluing

/-! Integral energy estimates for actual Lipschitz cutoff mixtures. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal
namespace Metric
variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- A unit-Lipschitz reference costs only the mass outside the cutoff core;
the recovery mismatch has its explicit L2 cost. -/
theorem integral_pointwiseLipschitz_cutoff_mix_le
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {F G χ : X → ℝ} {A D : ℝ≥0}
    (hF : LipschitzWith A F) (hG : LipschitzWith 1 G) (hχ : LipschitzWith D χ)
    (hχ01 : ∀ x, χ x ∈ Icc 0 1) {K : Set X} (hK : MeasurableSet K)
    (hχK : ∀ x ∈ K, χ x = 1) {ε : ℝ} (hε : 0 < ε) :
    (∫ x, (pointwiseLipschitz (fun y => G y + χ y * (F y - G y)) x).toReal ^ 2 ∂μ) ≤
      (1 + ε) * ((∫ x, (pointwiseLipschitz F x).toReal ^ 2 ∂μ) + μ.real Kᶜ) +
        ((1 + ε⁻¹) * (D : ℝ) ^ 2) * (∫ x, (F x - G x) ^ 2 ∂μ) := by
  simpa only [compl_empty, Measure.restrict_univ] using
    (integral_pointwiseLipschitz_cutoff_mix_le_localized μ hF hG hχ hχ01 hK hχK
      (J := ∅) MeasurableSet.empty (fun _ hx => False.elim hx) hε)
end Metric
