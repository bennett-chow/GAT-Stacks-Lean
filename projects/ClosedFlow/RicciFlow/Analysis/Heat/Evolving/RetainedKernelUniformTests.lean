/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelLimitMass
import RicciFlow.Analysis.Heat.Evolving.RetainedKernelIntegrable
import RicciFlow.Analysis.Integration.Measure.UniformTestIntegralLimit
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import RicciFlow.Analysis.Integration.Measure.MovingVolumeCompactTests
import RicciFlow.Analysis.Integration.Measure.UniformMovingTestLimit

/-! # Uniform compact test pairings with both original times varying -/
noncomputable section
open Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Analysis.Heat.Evolving
universe u
variable {E F H H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b C : ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
/-- The actual compact-test pairing is continuous in the observation point and
both original times, including the original endpoints at positive time gap. -/
theorem continuousOn_kernel_earlier_test_pairing
    (hg : LocallySmoothOn g (Icc a b)) (K : KernelFunction M)
    (hK : ContinuousOn (kernelUncurry K) (kernelDomain M a b))
    {S : Set ((ℝ × M) × ℝ)}
    (hS : ∀ z ∈ S, a ≤ z.2 ∧ z.2 < z.1.1 ∧ z.1.1 ≤ b)
    {f : M → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ContinuousOn (fun z => ∫ y, K z.1.2 z.1.1 y z.2 * f y
      ∂riemannianVolumeMeasure I M (g z.2)) S := by
  apply RicciFlow.Analysis.Integration.Measure.continuousOn_integral_moving_volume_compact
    hg (g a) continuousOn_snd (fun z hz => ⟨(hS z hz).1,
      (hS z hz).2.1.le.trans (hS z hz).2.2⟩) (Q := tsupport f)
  · have hk : ContinuousOn
        (fun p : ((ℝ × M) × ℝ) × M => K p.1.1.2 p.1.1.1 p.2 p.1.2) (S ×ˢ univ) :=
      hK.comp (show ContinuousOn
        (fun p : ((ℝ × M) × ℝ) × M => (p.1.1, (p.1.2, p.2))) (S ×ˢ univ) by fun_prop)
        (fun p hp => hS p.1 hp.1)
    exact hk.mul ((hf.comp continuous_snd).continuousOn)
  · exact hc
  · intro z _ y hy
    rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]

/-- For the same retained sequence, actual earlier-volume pairings of each fixed
compact test converge uniformly on every compact positive-gap parameter set.
The earlier time and its canonical volume vary throughout that set. -/
theorem retained_kernel_earlier_test_integral_tendstoUniformlyOn
    (hg : LocallySmoothOn g (Icc a b))
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (K : KernelFunction M)
    (hlim : TendstoLocallyUniformlyOn (fun i => kernelUncurry (A i).pullbackKernel)
      (kernelUncurry K) atTop (kernelDomain M a b))
    {S : Set ((ℝ × M) × ℝ)} (hS : IsCompact S)
    (hdom : ∀ z ∈ S, a ≤ z.2 ∧ z.2 < z.1.1 ∧ z.1.1 ≤ b)
    {f : M → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    TendstoUniformlyOn (fun i z => ∫ y, (A i).pullbackKernel z.1.2 z.1.1 y z.2 * f y
      ∂riemannianVolumeMeasure I M (g z.2))
      (fun z => ∫ y, K z.1.2 z.1.1 y z.2 * f y
        ∂riemannianVolumeMeasure I M (g z.2)) atTop S := by
  have hi (z : (ℝ × M) × ℝ) : Integrable f (riemannianVolumeMeasure I M (g z.2)) := by
    let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g z.2)
    exact hf.integrable_of_hasCompactSupport hc
  obtain ⟨B, hB, hbound⟩ :=
    RicciFlow.Analysis.Integration.Measure.exists_uniform_integral_abs_compact_test
      hg isCompact_Icc (g a) hf hc
  have hunif : TendstoUniformlyOn
      (fun i (p : ((ℝ × M) × ℝ) × M) => (A i).pullbackKernel p.1.1.2 p.1.1.1 p.2 p.1.2)
      (fun p => K p.1.1.2 p.1.1.1 p.2 p.1.2) atTop (S ×ˢ tsupport f) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (hS.prod hc)).mp
      (hlim.comp (fun p : ((ℝ × M) × ℝ) × M => (p.1.1, (p.1.2, p.2)))
        (fun p hp => hdom p.1 hp.1) (by fun_prop))
  have hfi : ∀ᶠ i in atTop, ∀ z ∈ S,
      Integrable (fun y => (A i).pullbackKernel z.1.2 z.1.1 y z.2 * f y)
        (riemannianVolumeMeasure I M (g z.2)) := by
    exact Eventually.of_forall fun i z hz =>
      LocallyIntegrable.integrable_smul_right_of_hasCompactSupport
        ((A i).integrable_pullbackKernel_earlier (hdom z hz).1
          (hdom z hz).2.1 (hdom z hz).2.2 z.1.2).locallyIntegrable hf hc
  have hvi : ∀ z ∈ S, Integrable (fun y => K z.1.2 z.1.1 y z.2 * f y)
      (riemannianVolumeMeasure I M (g z.2)) := by
    intro z hz
    have hk := (kernel_limit_earlier_integrable_mass_le_one L A (hdom z hz).1
      (hdom z hz).2.1 (hdom z hz).2.2 z.1.2 (fun y => K z.1.2 z.1.1 y z.2)
      (fun y => hlim.tendsto_at (a := (z.1, (z.2, y))) (hdom z hz))).2.2.1
    exact hk.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hf hc
  exact RicciFlow.Analysis.Integration.Measure.tendstoUniformlyOn_integral_mul_of_uniformOn_support
    (Z := (ℝ × M) × ℝ) (S := S) (Q := tsupport f)
    (fun z => riemannianVolumeMeasure I M (g z.2))
    (fun i z y => (A i).pullbackKernel z.1.2 z.1.1 y z.2)
    (fun z y => K z.1.2 z.1.1 y z.2) f (subset_tsupport f)
    (fun z _ => hi z) hB
    (fun z hz => hbound z.2 ⟨(hdom z hz).1, (hdom z hz).2.1.le.trans (hdom z hz).2.2⟩)
    hfi hvi hunif

end RicciFlow.Analysis.Heat.Evolving
