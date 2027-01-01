/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Compactness.Class
import RicciFlow.MeasureTheory.MetricVariance.Isometry
import RicciFlow.MeasureTheory.MetricVariance.WeakConvergence
import RicciFlow.MeasureTheory.Measure.ClosedBallMass

/-!
# Stability of Bamler's variance and closed-ball mass bounds
-/

open MeasureTheory ProbabilityMeasure Set Function TopologicalSpace Filter Metric
open scoped ENNReal Topology

universe u v

namespace Bamler.Compactness
/-- Isometric pushforward preserves the variance and closed-ball mass conditions. -/
theorem hasVarianceMassBounds_map_isometry {X : Type u} {Y : Type v}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SeparableSpace Y]
    (μ : ProbabilityMeasure X) {f : X → Y} (hf : Isometry f)
    (r : ℝ) (V : NNReal) (b : ℝ → ℝ) :
    HasVarianceMassBounds (μ.map f) r V b ↔ HasVarianceMassBounds μ r V b := by
  unfold HasVarianceMassBounds
  rw [ProbabilityMeasure.toMeasure_map, metricVariance_map_isometry _ _ hf]
  constructor <;> rintro ⟨hv, hm⟩
  · refine ⟨hv, fun δ hδ => ?_⟩
    have h := hm δ hδ
    change (μ.map f : Measure Y)
      {y | (μ.map f : Measure Y) (closedBall y (δ*r)) < ENNReal.ofReal (b δ)} ≤ _ at h
    rwa [measure_low_closedBall_mass_map_isometry μ hf] at h
  · refine ⟨hv, fun δ hδ => ?_⟩
    change (μ.map f : Measure Y)
      {y | (μ.map f : Measure Y) (closedBall y (δ*r)) < ENNReal.ofReal (b δ)} ≤ _
    rw [measure_low_closedBall_mass_map_isometry μ hf]
    exact hm δ hδ
/-- An eventual uniform variance and mass-distribution bound passes to a weak limit. -/
theorem hasVarianceMassBounds_of_tendsto {X : Type u}
    [MetricSpace X] [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    {r : ℝ} {V : NNReal} {b : ℝ → ℝ}
    (hμ : Tendsto μs atTop (𝓝 μ))
    (h : ∀ᶠ n in atTop, HasVarianceMassBounds (μs n) r V b) :
    HasVarianceMassBounds μ r V b := by
  refine ⟨metricVariance_le_of_tendsto hμ hμ (h.mono fun _ hn => hn.1), ?_⟩
  intro δ hδ
  exact measure_low_closedBall_mass_le_of_tendsto hμ (h.mono fun _ hn => hn.2 δ hδ)
/-- Restricting to the measure support preserves both controlled-class conditions. -/
theorem hasVarianceMassBounds_onSupport {X : Type u}
    [MetricSpace X] [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) (r : ℝ) (V : NNReal) (b : ℝ → ℝ) :
    HasVarianceMassBounds μ.onSupport r V b ↔ HasVarianceMassBounds μ r V b := by
  have h := hasVarianceMassBounds_map_isometry μ.onSupport isometry_subtype_coe r V b
  rw [onSupport_map_subtype] at h
  exact h.symm
end Bamler.Compactness
