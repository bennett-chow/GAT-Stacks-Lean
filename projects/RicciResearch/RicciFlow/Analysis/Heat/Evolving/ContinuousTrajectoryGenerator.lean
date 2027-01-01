/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelBackwardGenerator
import RicciFlow.Analysis.Heat.Evolving.ContinuousTrajectoryMarginals
/-!
# Generator of the constructed continuous backward heat law

The real-time marginal formula transfers the actual heat generator to path
expectations. Moving tests use the within-slab time derivative at endpoints.
This first-moment generator identity does not by itself assert a Markov law.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open scoped Topology Manifold ContDiff NNReal
open RicciFlow.Probability RicciFlow.Probability.MarkovProcess
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [Nonempty M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}

/-- The right infinitesimal expectation of smooth spacetime data along
the constructed continuous law is `Delta - partial_time` at its source. -/
theorem tendsto_backwardHeatContinuousTrajectory_moving_generator
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a < b) (z : Icc a b × M) (hz : a < (z.1 : ℝ))
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc a b ×ˢ univ)) :
    Tendsto (fun h : ℝ =>
      ((∫ path, u (path h.toNNReal).1 (path h.toNNReal).2
        ∂backwardHeatContinuousTrajectory hK hg hab z) - u z.1 z.2) / h)
      (𝓝[>] 0) (𝓝 (-parabolicResidualWithin g (Icc a b) u z.1 z.2)) := by
  apply (tendsto_kernelEvolution_backward_moving_generator
    hK hg hz z.1.property.2 u hu z.2).congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hz))] with h hh hsmall
  have hpos : 0 < h := hh
  have has : a ≤ (z.1 : ℝ) - h := by linarith only [hsmall]
  have hst : (z.1 : ℝ) - h ≤ z.1 := by linarith only [hpos]
  have hc : (backwardClock h.toNNReal z.1 : ℝ) = (z.1 : ℝ) - h := by
    rw [backwardClock_coe, Real.coe_toNNReal _ hpos.le, max_eq_right has]
  have huc : Continuous (fun w : Icc a b × M => u w.1 w.2) :=
    hu.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun w => ⟨w.1.property, mem_univ _⟩)
  have hm := congrArg (fun κ : Kernel (Icc a b × M) (Icc a b × M) => κ z)
    (backwardHeatContinuousTrajectory_map_eval hK hg hab h.toNNReal)
  rw [Kernel.map_apply _ (ContinuousPath.continuous_eval _).measurable] at hm
  have hi := congrArg (fun μ : Measure (Icc a b × M) => ∫ w, u w.1 w.2 ∂μ) hm
  rw [integral_map_of_stronglyMeasurable (ContinuousPath.continuous_eval _).measurable
    huc.stronglyMeasurable, backwardHeatTransition_apply,
    integral_map_of_stronglyMeasurable measurable_prodMk_left huc.stronglyMeasurable] at hi
  dsimp only [ContinuousPath.eval, Prod.fst, Prod.snd] at hi
  rw [hc, ← hK.kernelEvolution_eq_integral has hst z.1.property.2] at hi
  rw [hi]

/-- With spatial tests, the continuous backward heat law has infinitesimal
expectation given by the metric Laplacian, with generator normalization one. -/
theorem tendsto_backwardHeatContinuousTrajectory_generator
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a < b) (z : Icc a b × M) (hz : a < (z.1 : ℝ))
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) :
    Tendsto (fun h : ℝ =>
      ((∫ path, φ (path h.toNNReal).2
        ∂backwardHeatContinuousTrajectory hK hg hab z) - φ z.2) / h)
      (𝓝[>] 0) (𝓝 (sliceLaplacian g z.1 φ z.2)) := by
  simpa only [parabolicResidualWithin, derivWithin_fun_const, Pi.zero_apply,
    zero_sub, neg_neg] using tendsto_backwardHeatContinuousTrajectory_moving_generator
      hK hg hab z hz (fun _ => φ) (hφ.comp contMDiff_snd).contMDiffOn

end RicciFlow.Analysis.Heat.Evolving
