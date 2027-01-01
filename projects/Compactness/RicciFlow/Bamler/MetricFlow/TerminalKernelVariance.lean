/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Concentration
import RicciFlow.MeasureTheory.MetricVariance.VariableBoundLimit
/-! # Sharp concentration with a limiting terminal time -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
/-- Weak limits of old kernel rows with converging terminal times and pairwise
distances retain the sharp H-concentration bound at the limiting terminal time.
The initial rows need not have a separately supplied uniform moment bound. -/
theorem metricVariance_of_terminal_point_limits_le
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (S : I) (T : ℕ → I) (hST : ∀ n, S ≤ T n)
    (x y : ∀ n, F.Slice (T n)) {a d : ℝ}
    (ht : Tendsto (fun n => (T n : ℝ)) atTop (𝓝 a))
    (hd : Tendsto (fun n => dist (x n) (y n)) atTop (𝓝 d))
    (μ ν : ProbabilityMeasure (F.Slice S))
    (hμ : Tendsto (fun n => F.kernelProbability S (T n) (hST n) (x n)) atTop (𝓝 μ))
    (hν : Tendsto (fun n => F.kernelProbability S (T n) (hST n) (y n)) atTop (𝓝 ν)) :
    metricVariance (μ : Measure (F.Slice S)) ν ≤
      ENNReal.ofReal (d ^ 2) + ENNReal.ofReal ((H : ℝ) * (a - S)) := by
  have hc := (ENNReal.tendsto_ofReal (hd.pow 2)).add
    (ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (H : ℝ))).mul (ht.sub_const (S : ℝ))))
  apply MeasureTheory.metricVariance_le_of_tendsto_bound hμ hν hc
  exact Eventually.of_forall (fun n => by
    simpa only [ENNReal.ofReal_pow dist_nonneg, ← edist_dist, kernelProbability,
      Measure.coe_toProbabilityMeasure] using hF S (T n) (hST n) (x n) (y n))
end Bamler.MetricFlow
