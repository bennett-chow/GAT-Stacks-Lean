/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ContinuousTrajectory
/-!
# All real-time marginals of the continuous backward heat law

Continuity of bounded-test expectations extends the dense-time endpoint
laws to every nonnegative elapsed time. The clock is identified almost
surely for all times simultaneously by continuity and a countable dense set.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open scoped Topology Manifold ContDiff NNReal ENNReal BoundedContinuousFunction
open RicciFlow.Probability RicciFlow.Probability.MarkovProcess
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [Nonempty M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}

private theorem path_expectation_eq
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a < b) (z : Icc a b × M) (φ : M →ᵇ ℝ) (h : ℝ≥0) :
    (∫ path, φ (path h).2 ∂backwardHeatContinuousTrajectory hK hg hab z) =
      ∫ y, φ y ∂conjugateKernelMeasure g K z.1 z.2 (backwardClock h z.1) := by
  let μ := backwardHeatContinuousTrajectory hK hg hab z
  let : IsProbabilityMeasure μ := inferInstance
  have hc : Continuous (fun r : ℝ≥0 => ∫ path, φ (path r).2 ∂μ) := by
    apply continuous_of_dominated (bound := fun _ => ‖φ‖)
    · intro r
      exact (φ.continuous.comp (continuous_snd.comp
        (ContinuousPath.continuous_eval r))).aestronglyMeasurable
    · intro r
      exact Eventually.of_forall (fun path => φ.norm_coe_le_norm _)
    · exact integrable_const _
    · exact Eventually.of_forall
        (fun path => φ.continuous.comp (continuous_snd.comp path.continuous))
  have heq := ContinuousPath.denseRange_castOrderEmbedding.equalizer hc
    (continuous_backwardHeat_spatial_expectation hK hg z φ φ.continuous) (show
      (fun r : ℝ≥0 => ∫ path, φ (path r).2 ∂μ) ∘ DenseTime.castOrderEmbedding =
        (fun r : ℝ≥0 => ∫ y, φ y
          ∂conjugateKernelMeasure g K z.1 z.2 (backwardClock r z.1)) ∘
            DenseTime.castOrderEmbedding from by
      funext r
      have hm := congrArg (fun κ : Kernel (Icc a b × M) (Icc a b × M) => κ z)
        (backwardHeatContinuousTrajectory_map_eval_dense hK hg hab r)
      rw [Kernel.map_apply _ (ContinuousPath.continuous_eval _).measurable] at hm
      have hi := congrArg (fun ν : Measure (Icc a b × M) => ∫ w, φ w.2 ∂ν) hm
      have hφs : StronglyMeasurable (fun w : Icc a b × M => φ w.2) :=
        (φ.continuous.comp continuous_snd).stronglyMeasurable
      rw [integral_map_of_stronglyMeasurable (ContinuousPath.continuous_eval _).measurable
        hφs,
        backwardHeatTransition_apply, integral_map_of_stronglyMeasurable measurable_prodMk_left
        hφs] at hi
      exact hi)
  exact congrFun heq h

/-- At every real elapsed time the spatial endpoint has the actual conjugate
heat probability at the stopped earlier time. -/
theorem backwardHeatContinuousTrajectory_spatial_law
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a < b) (z : Icc a b × M) (h : ℝ≥0) :
    (backwardHeatContinuousTrajectory hK hg hab z).map (fun path => (path h).2) =
      conjugateKernelMeasure g K z.1 z.2 (backwardClock h z.1) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : IsProbabilityMeasure (conjugateKernelMeasure g K z.1 z.2 (backwardClock h z.1)) :=
    hK.isProbabilityMeasure_conjugate (backwardClock h z.1).property.1
      (backwardClock_le h z.1) z.1.property.2 z.2
  have hm : Measurable (fun path : ContinuousPath (Icc a b × M) => (path h).2) :=
    (continuous_snd.comp (ContinuousPath.continuous_eval h)).measurable
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro φ
  rw [integral_map_of_stronglyMeasurable hm φ.continuous.stronglyMeasurable]
  exact path_expectation_eq hK hg hab z φ h

/-- Almost surely, the physical-time coordinate equals the deterministic
stopped backward clock simultaneously at every real elapsed time. -/
theorem backwardHeatContinuousTrajectory_clock_ae
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a < b) (z : Icc a b × M) :
    ∀ᵐ path ∂backwardHeatContinuousTrajectory hK hg hab z,
      ∀ h : ℝ≥0, (path h).1 = backwardClock h z.1 := by
  have hq (r : DenseTime) :
      ∀ᵐ path ∂backwardHeatContinuousTrajectory hK hg hab z,
        (path (DenseTime.castOrderEmbedding r)).1 =
          backwardClock (DenseTime.castOrderEmbedding r) z.1 := by
    have hm := congrArg (fun κ : Kernel (Icc a b × M) (Icc a b × M) => κ z)
      (backwardHeatContinuousTrajectory_map_eval_dense hK hg hab r)
    rw [Kernel.map_apply _ (ContinuousPath.continuous_eval _).measurable] at hm
    refine ae_of_ae_map (f := ContinuousPath.eval (DenseTime.castOrderEmbedding r))
      (p := fun w : Icc a b × M => w.1 = backwardClock (DenseTime.castOrderEmbedding r) z.1)
      (ContinuousPath.continuous_eval _).measurable.aemeasurable ?_
    rw [hm, backwardHeatTransition_apply]
    apply (ae_map_iff measurable_prodMk_left.aemeasurable
      (isClosed_eq continuous_fst continuous_const).measurableSet).mpr
    exact Eventually.of_forall (fun _ => rfl)
  have hall := ae_all_iff.mpr hq
  filter_upwards [hall] with path hp
  have he := ContinuousPath.denseRange_castOrderEmbedding.equalizer
    (continuous_fst.comp path.continuous)
    (continuous_backwardClock.comp (continuous_id.prodMk continuous_const))
    (funext hp)
  intro h
  exact congrFun he h

/-- Every real-time spacetime marginal of the constructed continuous law
is the actual backward heat transition. -/
theorem backwardHeatContinuousTrajectory_map_eval
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a < b) (h : ℝ≥0) :
    (backwardHeatContinuousTrajectory hK hg hab).map (ContinuousPath.eval h) =
      backwardHeatTransition hK hg h := by
  ext z : 1
  rw [Kernel.map_apply _ (ContinuousPath.continuous_eval h).measurable,
    backwardHeatTransition_apply, ← backwardHeatContinuousTrajectory_spatial_law hK hg hab z h]
  have hs : Measurable (fun path : ContinuousPath (Icc a b × M) => (path h).2) :=
    (continuous_snd.comp (ContinuousPath.continuous_eval h)).measurable
  rw [Measure.map_map measurable_prodMk_left hs]
  apply Measure.map_congr
  filter_upwards [backwardHeatContinuousTrajectory_clock_ae hK hg hab z] with path hp
  exact Prod.ext (hp h) rfl

/-- Before reaching the first slice, the spatial endpoint law is exactly
the conjugate heat probability at physical time t minus elapsed time. -/
theorem backwardHeatContinuousTrajectory_spatial_law_of_le
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a < b) (z : Icc a b × M) (h : ℝ≥0) (hh : (h : ℝ) ≤ (z.1 : ℝ) - a) :
    (backwardHeatContinuousTrajectory hK hg hab z).map (fun path => (path h).2) =
      conjugateKernelMeasure g K z.1 z.2 ((z.1 : ℝ) - h) := by
  rw [backwardHeatContinuousTrajectory_spatial_law, backwardClock_coe,
    max_eq_right (by linarith only [hh])]

end RicciFlow.Analysis.Heat.Evolving
