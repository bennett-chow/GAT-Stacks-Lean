/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Concentration
import RicciFlow.MeasureTheory.MetricVariance.WeakConvergence
import RicciFlow.MeasureTheory.MetricVariance.Isometry
/-! # Concentration bounds pass to weak limits of embedded point kernels -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
/-- Two weak limits of isometrically embedded backward point kernels retain
the original concentration bound whenever all approximating times are at least
the proposed new time. Infinite moment conventions are preserved. -/
theorem metricVariance_of_kernel_limits_le
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (T : I) (r : ℕ → I) (hrT : ∀ n, r n ≤ T) {a : ℝ}
    (ha : ∀ n, a ≤ (r n : ℝ))
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z]
    (i : ∀ n, F.Slice (r n) → Z) (hi : ∀ n, Isometry (i n))
    (x y : F.Slice T) (μ ν : ProbabilityMeasure Z)
    (hμ : Tendsto (fun n => (F.kernelProbability (r n) T (hrT n) x).map (i n)) atTop (𝓝 μ))
    (hν : Tendsto (fun n => (F.kernelProbability (r n) T (hrT n) y).map (i n)) atTop (𝓝 ν)) :
    metricVariance (μ : Measure Z) ν ≤
      edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * ((T : ℝ) - a)) := by
  apply metricVariance_le_of_tendsto hμ hν
  apply Eventually.of_forall
  intro n
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [metricVariance_map_isometry _ _ (hi n)]
  exact (hF (r n) T (hrT n) x y).trans (add_le_add le_rfl
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (ha n) (T : ℝ)) H.coe_nonneg)))
end Bamler.MetricFlow
