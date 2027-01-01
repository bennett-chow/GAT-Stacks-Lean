/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalTerminalEntropyOnBoundedAges
import RicciFlow.VolumeDichotomy.ClosedOriginalUniformPairGaussian
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianPairMoment
import RicciFlow.VolumeDichotomy.ClosedPhysicalTrajectoryDrift

/-! # First-moment localization of spacetime sublevels of the actual distinguished potential -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- One constant and one source tail bound the true distinguished distance moment at all
spacetime points with bounded terminal kernel potential in a fixed backward time band. -/
theorem eventually_original_moment_on_distinguished_potential_sublevel
    (dim : 2 ≤ Module.finrank ℝ E) (A C : ℝ) :
    ∃ D : ℝ≥0, ∀ᶠ i in atTop, ∀ z : (P.poleRows (some i)).flow.SpaceTime,
      ∀ clock : z.time ≤ (P.terminalRow i).time, (z.time : ℝ) ∈ Ico (h - A) h →
      kernelPotential (P.metric i) (P.originalKernel i) z.time h (P.pole i) z.point.val ≤ C →
        (∫⁻ y, edist z.point y ∂(P.poleRows (some i)).flow.kernel z.time
          (P.terminalRow i).time clock (P.terminalRow i).point) ≤ (D : ℝ≥0∞) := by
  let n := (Module.finrank ℝ E : ℝ)
  let Z := coarsePairGaussianCoefficient (Module.finrank ℝ E) (n / 2)
  obtain ⟨Y,_,floor⟩ := P.eventually_terminal_pole_nash_on_bounded_ages A
  let d := Real.sqrt (64 * max 0 (Real.log Z + C + Y + n / 2 + n * Real.log (4 * Real.pi)))
  refine ⟨(d * Real.sqrt A).toNNReal,?_⟩
  filter_upwards [floor,original_eventually_pair_gaussian_on_bounded_window P dim A]
    with i ent pair z clock window cap
  have estimate := actual_kernel_first_moment_le_of_pair_gaussian_and_potential
    (P.originalKernel_on_slab i) z.time.2.1 window.2 le_rfl (P.pole i) z.point.val
    (by norm_num : (0 : ℝ) < 64) (coarsePairGaussianCoefficient_pos _ _)
    (pair z.time h (by linarith only [window.1,hh]) window.2 le_rfl (P.pole i) z.point.val)
    cap (ent z.time window)
  rw [P.original_dirac_kernel_moment_eq_physical i z.time (P.terminalRow i).time clock,
    P.terminalRow_original_point]
  apply estimate.trans
  change ENNReal.ofReal (d * Real.sqrt (h - (z.time : ℝ))) ≤ ENNReal.ofReal (d * Real.sqrt A)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (by linarith only [window.1])) (Real.sqrt_nonneg _))

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
