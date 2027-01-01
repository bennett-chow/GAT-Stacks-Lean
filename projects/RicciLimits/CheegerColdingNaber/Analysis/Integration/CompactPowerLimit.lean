/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.PowerGradientDistribution

/-! Compact-set convergence of positive-power square-root regularizations. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace DifferentialGeometry

/-- Positive-power square-root regularizations converge in integral on every
compact set for a locally finite measure. The energy may vanish. -/
theorem tendsto_setIntegral_sqrt_add_rpow
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {e : X → ℝ} (he : Continuous e) {K : Set X} (hK : IsCompact K)
    {β : ℝ} (hβ : 0 ≤ β) {ε : ℕ → ℝ} (hε : ∀ i, ε i ≤ 1)
    (hεzero : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x in K, Real.sqrt (ε i + e x) ^ β ∂μ) atTop
      (𝓝 (∫ x in K, Real.sqrt (e x) ^ β ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => Real.sqrt (1 + e x) ^ β)
  · exact Eventually.of_forall fun i =>
      (((continuous_const.add he).sqrt).rpow_const
        (fun _ => Or.inr hβ)).aestronglyMeasurable
  · exact Eventually.of_forall fun i => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) β)]
      exact Real.rpow_le_rpow (Real.sqrt_nonneg _)
        (Real.sqrt_le_sqrt (by linarith [hε i])) hβ
  · exact (((continuous_const.add he).sqrt).rpow_const
      (fun _ => Or.inr hβ)).continuousOn.integrableOn_compact hK
  · exact Eventually.of_forall fun x => by
      have hh := (Real.continuous_sqrt.tendsto (0 + e x)).comp (hεzero.add_const (e x))
      simpa only [zero_add, Function.comp_apply] using!
        (Real.continuous_rpow_const hβ).tendsto _ |>.comp hh

end DifferentialGeometry
