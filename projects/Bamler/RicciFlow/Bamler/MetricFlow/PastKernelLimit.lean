/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.KernelMixtureTransport
import RicciFlow.Bamler.MetricFlow.TerminalKernelVariance
import RicciFlow.MeasureTheory.WassersteinOne.Space
/-! # Simultaneously approximated backward kernels from a new terminal slice -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
/-- Actual kernels into the old strict past, with simultaneous paired original-point
approximations. This is analytic limit data, not a metric flow: the semigroup,
concentration and Gaussian laws are derived in subsequent theorems. -/
structure PastKernelLimit
    {I : Set ℝ} (F : MetricFlow.{u} I) (a : ℝ)
    (X : Type v) [MetricSpace X] [MeasurableSpace X] where
  /-- The actual measurable backward kernels from the new source space. -/
  kernel : ∀ S : {s : I // (s : ℝ) < a}, Kernel X (F.Slice S.1)
  /-- Each row is a probability measure. -/
  markov : ∀ S, IsMarkovKernel (kernel S)
  /-- One paired original-point sequence approximates both points in distance
  and every old-past kernel simultaneously. -/
  approximation : ∀ x y : X, ∃ (T : ℕ → I) (haT : ∀ n, a < (T n : ℝ))
      (p q : ∀ n, F.Slice (T n)),
      Tendsto (fun n => (T n : ℝ)) atTop (𝓝 a) ∧
      Tendsto (fun n => dist (p n) (q n)) atTop (𝓝 (dist x y)) ∧
      ∀ S, Tendsto (fun n => wassersteinOnePrimal
          (F.kernelProbability S.1 (T n) (S.property.trans (haT n)).le (p n))
          ((kernel S) x).toProbabilityMeasure) atTop (𝓝 0) ∧
        Tendsto (fun n => wassersteinOnePrimal
          (F.kernelProbability S.1 (T n) (S.property.trans (haT n)).le (q n))
          ((kernel S) y).toProbabilityMeasure) atTop (𝓝 0)
attribute [instance] PastKernelLimit.markov
namespace PastKernelLimit
variable {I : Set ℝ} {F : MetricFlow.{u} I} {a : ℝ}
  {X : Type v} [MetricSpace X] [MeasurableSpace X]
/-- The limiting kernels reproduce through any old intermediate slice. -/
theorem kernel_comp (K : PastKernelLimit F a X)
    (S R : {s : I // (s : ℝ) < a}) (hSR : S.1 ≤ R.1) :
    F.kernel S.1 R.1 hSR ∘ₖ K.kernel R = K.kernel S := by
  apply F.kernel_comp_of_point_approximations S.1 R.1 hSR
  intro x
  obtain ⟨T, haT, p, _, _, _, hlim⟩ := K.approximation x x
  exact ⟨T, fun n => (R.property.trans (haT n)).le, p, (hlim S).1, (hlim R).1⟩
/-- Original H-concentration passes to the new terminal points with the same H. -/
theorem concentration (K : PastKernelLimit F a X)
    {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (S : {s : I // (s : ℝ) < a}) (x y : X) :
    metricVariance (K.kernel S x) (K.kernel S y) ≤
      edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * (a - S.1)) := by
  obtain ⟨T, haT, p, q, ht, hd, hlim⟩ := K.approximation x y
  have hh := F.metricVariance_of_terminal_point_limits_le hF S.1 T
    (fun n => (S.property.trans (haT n)).le) p q ht hd
    (K.kernel S x).toProbabilityMeasure (K.kernel S y).toProbabilityMeasure
    (tendsto_of_wassersteinOnePrimal_tendsto_zero (hlim S).1)
    (tendsto_of_wassersteinOnePrimal_tendsto_zero (hlim S).2)
  simpa only [Measure.coe_toProbabilityMeasure, ENNReal.ofReal_pow dist_nonneg,
    ← edist_dist] using hh
/-- The limiting rows contract source distances in primal transport. -/
theorem lipschitz (K : PastKernelLimit F a X)
    (S : {s : I // (s : ℝ) < a}) :
    LipschitzWith 1 (fun x =>
      WassersteinOne.ofProbabilityMeasure (K.kernel S x).toProbabilityMeasure) := by
  intro x y
  obtain ⟨T, haT, p, q, _, hd, hlim⟩ := K.approximation x y
  have hx : Tendsto (fun n => WassersteinOne.ofProbabilityMeasure
      (F.kernelProbability S.1 (T n) (S.property.trans (haT n)).le (p n))) atTop
      (𝓝 (WassersteinOne.ofProbabilityMeasure (K.kernel S x).toProbabilityMeasure)) :=
    tendsto_iff_edist_tendsto_0.mpr (hlim S).1
  have hy : Tendsto (fun n => WassersteinOne.ofProbabilityMeasure
      (F.kernelProbability S.1 (T n) (S.property.trans (haT n)).le (q n))) atTop
      (𝓝 (WassersteinOne.ofProbabilityMeasure (K.kernel S y).toProbabilityMeasure)) :=
    tendsto_iff_edist_tendsto_0.mpr (hlim S).2
  have hh := le_of_tendsto_of_tendsto (hx.edist hy) (ENNReal.tendsto_ofReal hd)
    (Eventually.of_forall (fun n => by
      simpa only [WassersteinOne.edist_eq, ← edist_dist] using
        F.wassersteinOnePrimal_kernel_le_edist S.1 (T n)
          (S.property.trans (haT n)).le (p n) (q n)))
  simpa only [ENNReal.coe_one, one_mul, ← edist_dist] using hh
end PastKernelLimit
end Bamler.MetricFlow
