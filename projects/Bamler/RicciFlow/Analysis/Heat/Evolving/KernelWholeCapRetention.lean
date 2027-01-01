/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelUniformRetention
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

attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected

/-- The same eventual test deficits control the whole actual cap tail, including
its added region. The original test and pole lie in the same retained core before
the exact canonical-volume transport identity is applied. -/
theorem retained_kernel_eventual_uniform_whole_cap_retention
    (hg : LocallySmoothOn g (Icc a b))
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (hcover : ∀ Q : Set M, IsCompact Q → ∃ n, ∀ i ≥ n, Q ⊆ interior (L i))
    (K : KernelFunction M)
    (hK : ContinuousOn (kernelUncurry K) (kernelDomain M a b))
    (hlim : TendstoLocallyUniformlyOn (fun i => kernelUncurry (A i).pullbackKernel)
      (kernelUncurry K) atTop (kernelDomain M a b))
    (hmass : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
      (∫ y, K x t y s ∂riemannianVolumeMeasure I M (g s)) = 1)
    (f : ℕ → M → ℝ) (hf : ∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f n))
    (hc : ∀ n, HasCompactSupport (f n)) (hb : ∀ n x, f n x ∈ Icc 0 1)
    (hmono : ∀ x, Monotone (fun n => f n x))
    (hflim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 1))
    {S : Set ((ℝ × M) × ℝ)} (hS : IsCompact S)
    (hdom : ∀ z ∈ S, a ≤ z.2 ∧ z.2 < z.1.1 ∧ z.1.1 ≤ b) :
    ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∃ j₀, ∀ j ≥ j₀,
      tsupport (f n) ⊆ (A j).source ∧
      ∀ z ∈ S, ∃ x : (A j).source, x.val = z.1.2 ∧
        let q := (Subtype.val : (A j).target → (A j).N).extend
          (fun y : (A j).target => f n ((A j).core.symm y).val) 0
        let tail := ∫ y, (A j).kernel ((A j).core x).val z.1.1 y z.2 * (1 - q y)
          ∂sliceVolume (A j).metric z.2
        tail ∈ Ico 0 ε ∧ tail = 1 - ∫ y, (A j).pullbackKernel z.1.2 z.1.1 y z.2 * f n y
          ∂riemannianVolumeMeasure I M (g z.2) := by
  classical
  have hret := retained_kernel_eventual_uniform_test_deficit hg L A K hK hlim hmass
    f (fun n => (hf n).continuous) hc hb hmono hflim hS hdom
  have hcores (Q : Set M) (hQ : IsCompact Q) : ∃ k, ∀ j ≥ k, Q ⊆ (A j).source := by
    obtain ⟨k, hk⟩ := hcover Q hQ
    exact ⟨k, fun j hj => (hk j hj).trans (interior_subset.trans (A j).contains)⟩
  obtain ⟨k, hk⟩ := hcores ((fun z : (ℝ × M) × ℝ => z.1.2) '' S)
    (hS.image (continuous_snd.comp continuous_fst))
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := hret ε hε
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨j₀, hj₀⟩ := hn₀ n hn
  obtain ⟨l, hl⟩ := hcores (tsupport (f n)) (hc n)
  refine ⟨max j₀ (max k l), fun j hj => ?_⟩
  have hj0 : j₀ ≤ j := (le_max_left _ _).trans hj
  have hjk : k ≤ j := (le_max_left _ _).trans ((le_max_right _ _).trans hj)
  have hjl : l ≤ j := (le_max_right _ _).trans ((le_max_right _ _).trans hj)
  refine ⟨hl j hjl, fun z hz => ?_⟩
  let x : (A j).source := ⟨z.1.2, hk j hjk ⟨z, hz, rfl⟩⟩
  refine ⟨x, rfl, ?_⟩
  have ht := (A j).whole_cap_tail_eq_test_deficit (hdom z hz).1 (hdom z hz).2.1
    (hdom z hz).2.2 x (hf n) (hc n) (hl j hjl) (hb n)
  exact ⟨⟨ht.1, ht.2.trans_lt (hj₀ j hj0 z hz).2⟩, ht.2⟩

end RicciFlow.Analysis.Heat.Evolving
