/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalUniformPairGaussian
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianPairMoment
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowTwoPointKernel

/-! # A uniform row moment bound using only two physical point evaluations -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Once the two physical times are fixed, one tail handles all source and target
points, potential thresholds, and entropy floors at those times. -/
theorem eventually_physical_moment_of_kernel_threshold (dim : 2 ≤ Module.finrank ℝ E)
    {s t : ℝ} (st : s < t) (endTime : t ≤ h) :
    let n := (Module.finrank ℝ E : ℝ)
    let Z := coarsePairGaussianCoefficient (Module.finrank ℝ E) (n/2)
    ∀ᶠ i in atTop, ∀ (u v : N) (C Y : ℝ),
      Real.exp (-C - n/2*Real.log (4*Real.pi*(t-s))) ≤ P.originalKernel i u t v s →
      -Y ≤ pointedNashEntropy (P.metric i) (P.originalKernel i) s t u →
      (∫⁻ z, riemannianEDistOf (P.metric i s) v z
        ∂conjugateKernelMeasure (P.metric i) (P.originalKernel i) t u s) ≤
        ENNReal.ofReal (Real.sqrt (64 * max 0
          (Real.log Z + C + Y + n/2 + n * Real.log (4*Real.pi))) * Real.sqrt (t-s)) := by
  intro n Z
  have deep := (tendsto_natCast_atTop_atTop (R := ℝ)).comp P.depth_tendsto
  filter_upwards [deep.eventually_ge_atTop (-s),
    original_eventually_pair_gaussian_on_bounded_window P dim (-s)] with i di pair u v C Y low floor
  have left : -((P.depth i : ℝ)+1) ≤ s := by
    linarith only [show -s ≤ (P.depth i : ℝ) from di]
  have logle := Real.log_le_log (Real.exp_pos _) low
  rw [Real.log_exp] at logle
  have upper : kernelPotential (P.metric i) (P.originalKernel i) s t u v ≤ C := by
    change -Real.log (P.originalKernel i u t v s) - n/2*Real.log (4*Real.pi*(t-s)) ≤ C
    linarith only [logle]
  exact actual_kernel_first_moment_le_of_pair_gaussian_and_potential (P.originalKernel_on_slab i)
    left st endTime u v (by norm_num : (0 : ℝ) < 64) (coarsePairGaussianCoefficient_pos _ _)
    (pair s t (by simp) st endTime u v) upper floor

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
