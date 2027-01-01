/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.RetainedKernelUniformTests
import RicciFlow.Analysis.Heat.Evolving.RetainedKernelRetentionInputs
import RicciFlow.Analysis.Integration.Measure.UniformMassTests
import RicciFlow.Analysis.Heat.Evolving.RetainedKernelIntegrable
import RicciFlow.Analysis.Integration.Measure.UniformTestIntegralLimit
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import RicciFlow.Analysis.Integration.Measure.MovingVolumeCompactTests
import RicciFlow.Analysis.Integration.Measure.UniformMovingTestLimit

/-! # Uniform eventual deficits for the same actual retained sequence -/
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

/-- Conservation of the actual limit mass gives eventual uniform test deficits:
first choose a sufficiently large original compact test, then a sufficiently late
member of the same retained cap sequence. Both times vary on the compact set. -/
theorem retained_kernel_eventual_uniform_test_deficit
    (hg : LocallySmoothOn g (Icc a b))
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (K : KernelFunction M)
    (hK : ContinuousOn (kernelUncurry K) (kernelDomain M a b))
    (hlim : TendstoLocallyUniformlyOn (fun i => kernelUncurry (A i).pullbackKernel)
      (kernelUncurry K) atTop (kernelDomain M a b))
    (hmass : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
      (∫ y, K x t y s ∂riemannianVolumeMeasure I M (g s)) = 1)
    (f : ℕ → M → ℝ) (hf : ∀ n, Continuous (f n)) (hc : ∀ n, HasCompactSupport (f n))
    (hb : ∀ n x, f n x ∈ Icc 0 1) (hmono : ∀ x, Monotone (fun n => f n x))
    (hflim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 1))
    {S : Set ((ℝ × M) × ℝ)} (hS : IsCompact S)
    (hdom : ∀ z ∈ S, a ≤ z.2 ∧ z.2 < z.1.1 ∧ z.1.1 ≤ b) :
    ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∃ j₀, ∀ j ≥ j₀, ∀ z ∈ S,
      0 ≤ 1 - ∫ y, (A j).pullbackKernel z.1.2 z.1.1 y z.2 * f n y
        ∂riemannianVolumeMeasure I M (g z.2) ∧
      (1 - ∫ y, (A j).pullbackKernel z.1.2 z.1.1 y z.2 * f n y
        ∂riemannianVolumeMeasure I M (g z.2)) < ε := by
  have hdata (z : (ℝ × M) × ℝ) (hz : z ∈ S) :=
    kernel_limit_earlier_integrable_mass_le_one L A (hdom z hz).1
      (hdom z hz).2.1 (hdom z hz).2.2 z.1.2 (fun y => K z.1.2 z.1.1 y z.2)
      (fun y => hlim.tendsto_at (a := (z.1, (z.2, y))) (hdom z hz))
  have huniform := RicciFlow.Analysis.Integration.Measure.uniform_integral_unit_tests_of_mass_one
    hS (fun z : (ℝ × M) × ℝ => riemannianVolumeMeasure I M (g z.2))
    (fun z y => K z.1.2 z.1.1 y z.2) (fun z hz => (hdata z hz).2.2.1)
    (fun z hz => Eventually.of_forall (hdata z hz).2.1)
    (fun z hz => hmass z.2 z.1.1 (hdom z hz).1 (hdom z hz).2.1 (hdom z hz).2.2 z.1.2)
    f (fun n => (hf n).stronglyMeasurable) hb hmono hflim
    (fun n => continuousOn_kernel_earlier_test_pairing hg K hK hdom (hf n) (hc n))
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp huniform) (ε / 2) (half_pos hε))
  refine ⟨n₀, fun n hn => ?_⟩
  have hfixed := retained_kernel_earlier_test_integral_tendstoUniformlyOn
    hg L A K hlim hS hdom (hf n) (hc n)
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp hfixed) (ε / 2) (half_pos hε))
  refine ⟨j₀, fun j hj z hz => ?_⟩
  constructor
  · exact sub_nonneg.mpr ((A j).integral_pullbackKernel_unit_test_mem_Icc
      (hdom z hz).1 (hdom z hz).2.1 (hdom z hz).2.2 z.1.2 (hf n) (hc n) (hb n)).2
  · have ha := hn₀ n hn z hz
    have hb' := hj₀ j hj z hz
    rw [Real.dist_eq] at ha hb'
    linarith [(abs_lt.mp ha).1, (abs_lt.mp ha).2, (abs_lt.mp hb').1, (abs_lt.mp hb').2]

end RicciFlow.Analysis.Heat.Evolving
