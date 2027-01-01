/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.RelaxedBoundaryPerturbation

/-! Boundary lower bounds survive strong upper-slope relaxation. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- A boundary-competitor lower bound for a unit-Lipschitz reference survives
relaxation. The collar error vanishes by full open-ball mass and strong L2
convergence; no energy convergence of the actual slopes is assumed. -/
theorem le_energy_relaxedSlope_of_boundary_lower_bound
    (μ : Measure X) [IsProbabilityMeasure μ] (p : X) {R : ℝ} (hR : 0 < R)
    (hmass : μ (ball p R) = 1) {H : X → ℝ} (hH : LipschitzWith 1 H)
    (hHmem : MemLp H 2 μ) {c : ℝ}
    (hlower : ∀ (V : X → ℝ) (A : ℝ≥0), LipschitzWith A V →
      ∀ s : ℝ, 0 < s → s < R → (∀ x, s ≤ dist x p → V x = H x) →
        c ≤ ∫ x, (pointwiseLipschitz V x).toReal ^ 2 ∂μ)
    {g : Lp ℝ 2 μ} (hrel : IsRelaxedSlope μ (hHmem.toLp H) g) :
    c ≤ ∫ x, g x ^ 2 ∂μ := by
  apply le_energy_relaxedSlope_of_ae_boundary_lower_bound μ p hR hmass hH
    (r₀ := 0) hR hlower _ hrel
  filter_upwards [hHmem.coeFn_toLp] with x hx
  exact fun _ => hx

end MeasureTheory
