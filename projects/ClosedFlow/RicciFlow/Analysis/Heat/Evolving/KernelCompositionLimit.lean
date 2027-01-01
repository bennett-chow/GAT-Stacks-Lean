/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelCompositionTestLimit
import RicciFlow.Analysis.Heat.Evolving.KernelLimitGlobalBounds
import RicciFlow.Analysis.Heat.Evolving.RetainedKernelCapBound
import RicciFlow.Analysis.Heat.Evolving.RetainedKernelCompositionInputs
import RicciFlow.Analysis.Heat.Evolving.KernelUniformRetention
import RicciFlow.Topology.Manifold.CanonicalCompactTests
import RicciFlow.Analysis.Integration.Measure.TestApproximationLimit
import RicciFlow.Analysis.Heat.Evolving.RetainedKernelIntegrable
import RicciFlow.Analysis.Integration.Measure.UniformTestIntegralLimit
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.MetricSpace.Algebra

/-! # Compact test pairings of the same original kernel limit -/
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

/-- Composition of the actual conserved closed-approximation limit. The common
whole-cap bound controls the second factor on the added region. Compact-test
convergence is passed first, then the test index tends to infinity; neither cap
monotonicity nor composition of the limit is assumed. -/
theorem kernel_composition_of_conserved_closed_limit
    (hn : 0 < Module.finrank ℝ E) (hg : LocallySmoothOn g (Icc a b))
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (hcover : ∀ Q : Set M, IsCompact Q → ∃ n, ∀ i ≥ n, Q ⊆ interior (L i))
    (K : KernelFunction M)
    (hK : ContinuousOn (kernelUncurry K) (kernelDomain M a b))
    (hlim : TendstoLocallyUniformlyOn (fun i => kernelUncurry (A i).pullbackKernel)
      (kernelUncurry K) atTop (kernelDomain M a b))
    (hmass : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
      (∫ y, K x t y s ∂riemannianVolumeMeasure I M (g s)) = 1)
    {s r t : ℝ} (has : a ≤ s) (hsr : s < r) (hrt : r < t) (htb : t ≤ b) (x y : M) :
    Integrable (fun z => K x t z r * K z r y s) (riemannianVolumeMeasure I M (g r)) ∧
      K x t y s = ∫ z, K x t z r * K z r y s ∂riemannianVolumeMeasure I M (g r) := by
  obtain ⟨D, hD⟩ := exists_eventual_uniform_whole_cap_kernel_bound hn hg L A hcover
    has hsr (hrt.le.trans htb) y
  have hB := kernel_limit_later_bound_of_whole_caps L A K y D hD
    (fun z => hlim.tendsto_at (a := ((r, z), (s, y))) ⟨has, hsr, hrt.le.trans htb⟩)
  have hpi := kernel_composition_integrable_of_later_bound L A K hK hlim
    has hsr hrt htb x y hB.1
  refine ⟨hpi, ?_⟩
  have hpos (s t : ℝ) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x y : M) :
      0 ≤ K x t y s :=
    ge_of_tendsto (hlim.tendsto_at (a := ((t, x), (s, y))) ⟨has, hst, htb⟩)
      (Eventually.of_forall fun i => (A i).pullbackKernel_nonneg has hst htb x y)
  obtain ⟨f, hf, hmono, _, hflim⟩ :=
    RicciFlow.Topology.Manifold.exists_smooth_compact_unit_tests (I := I) (M := M)
  have hfixed n := retained_kernel_composition_test_tendsto L A K hK hlim
    has hsr hrt htb x y hB.1 hB.2 (hf n).1.continuous (hf n).2.1
  have htests := RicciFlow.Analysis.Integration.Measure.integral_monotone_unit_tests hpi
    (Eventually.of_forall fun z => mul_nonneg (hpos r t (has.trans hsr.le) hrt htb x z)
      (hpos s r has hsr (hrt.le.trans htb) z y))
    (fun n => (hf n).1.continuous.stronglyMeasurable.aestronglyMeasurable)
    (fun n => Eventually.of_forall (hf n).2.2)
    (Eventually.of_forall hmono) (Eventually.of_forall hflim)
  have hpoint := hlim.tendsto_at (a := ((t, x), (s, y))) ⟨has, hsr.trans hrt, htb⟩
  apply RicciFlow.Analysis.Integration.Measure.eq_of_ordered_test_limits
    hpoint hfixed htests.2.2.2.2
  have hret := retained_kernel_eventual_uniform_test_deficit hg L A K hK hlim hmass f
    (fun n => (hf n).1.continuous) (fun n => (hf n).2.1) (fun n => (hf n).2.2)
    hmono hflim (S := {((t, x), r)}) isCompact_singleton (by
      intro z hz
      rcases Set.mem_singleton_iff.mp hz with rfl
      exact ⟨has.trans hsr.le, hrt, htb⟩)
  have hcores (Q : Set M) (hQ : IsCompact Q) : ∃ k, ∀ j ≥ k, Q ⊆ (A j).source := by
    obtain ⟨k, hk⟩ := hcover Q hQ
    exact ⟨k, fun j hj => (hk j hj).trans (interior_subset.trans (A j).contains)⟩
  obtain ⟨k, hk⟩ := hcores {x} isCompact_singleton
  intro ε hε
  have hδ : 0 < ε / ((D : ℝ) + 1) := by positivity
  obtain ⟨n₀, hn₀⟩ := hret (ε / ((D : ℝ) + 1)) hδ
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨j₀, hj₀⟩ := hn₀ n hn
  obtain ⟨l, hl⟩ := hcores (tsupport (f n)) (hf n).2.1
  filter_upwards [hD, eventually_ge_atTop j₀, eventually_ge_atTop k,
    eventually_ge_atTop l] with j hjD hj0 hjk hjl
  obtain ⟨hy, hjD⟩ := hjD
  let xj : (A j).source := ⟨x, hk j hjk (mem_singleton x)⟩
  let yj : (A j).source := ⟨y, hy⟩
  have herr := (A j).abs_composition_test_error_le xj yj has hsr hrt htb hjD
    (hf n).1 (hf n).2.1 (hl j hjl) (hf n).2.2
  have hdef := (hj₀ j hj0 ((t, x), r) (mem_singleton _)).2
  calc
    _ ≤ (D : ℝ) * (1 - ∫ z, (A j).pullbackKernel x t z r * f n z
        ∂riemannianVolumeMeasure I M (g r)) := herr
    _ ≤ (D : ℝ) * (ε / ((D : ℝ) + 1)) := mul_le_mul_of_nonneg_left hdef.le D.coe_nonneg
    _ ≤ ((D : ℝ) + 1) * (ε / ((D : ℝ) + 1)) := by
      exact mul_le_mul_of_nonneg_right (by linarith) hδ.le
    _ = ε := by field_simp

end RicciFlow.Analysis.Heat.Evolving
