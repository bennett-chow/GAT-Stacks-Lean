/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.RetainedKernelTestIntegrals
import RicciFlow.Analysis.Heat.Evolving.ApproximantInitialEstimates

/-! # One uniform compact-data initial estimate for the retained original sequence -/
noncomputable section
open Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff ENNReal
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
  {g : ℝ → SmoothRiemannianMetric I M} {a b C : ℝ} {L : Set M}
attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Every compact smooth original datum has one affine initial-time bound for
all sufficiently late retained scalar kernels, uniformly in both original times
and every original spatial point, including points outside a varying core. -/
theorem exists_retained_kernel_uniform_initial_estimate
    (hab : a < b) (hg : LocallySmoothOn g (Icc a b))
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (hcover : ∀ Q : Set M, IsCompact Q → ∃ n, ∀ i ≥ n, Q ⊆ interior (L i))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ i in atTop,
      ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
        |(∫ y, (A i).pullbackKernel x t y s * f y
          ∂riemannianVolumeMeasure I M (g s)) - f x| ≤ D * (t - s) := by
  classical
  have hcores (Q : Set M) (hQ : IsCompact Q) : ∃ n, ∀ i ≥ n, Q ⊆ (A i).source := by
    obtain ⟨n, hn⟩ := hcover Q hQ
    exact ⟨n, fun i hi => (hn i hi).trans (interior_subset.trans (A i).contains)⟩
  obtain ⟨D, hD, n, hn⟩ := exists_uniform_approximant_kernel_initial_estimate
    g hab hg (fun i => (A i).metric) (fun i => (A i).source) (fun i => (A i).target)
    (fun i => (A i).core) (fun i t _ => (A i).pullback t) hcores
    (fun i => (A i).kernel) (fun i => (A i).isKernel) hf hc
  obtain ⟨m, hm⟩ := hcores (tsupport f) hc
  refine ⟨D, hD, ?_⟩
  filter_upwards [eventually_ge_atTop n, eventually_ge_atTop m] with i hi him
  intro s t has hst htb x
  by_cases hx : x ∈ (A i).source
  · let z : (A i).source := ⟨x, hx⟩
    let : SigmaCompactSpace (A i).source := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I (A i).source.isOpen)
    have hq := RicciFlow.Topology.Manifold.smooth_compact_core_test_transport
      (A i).source (A i).target (A i).core hf hc (hm i him)
    have hh := hn i hi s ⟨has, hst.trans_le htb⟩ t ⟨hst.le, htb⟩ ((A i).core z).val
    simp only [kernelEvolution, ite_eq_right hst.ne'] at hh
    rw [hq.2.2.2.1 z] at hh
    have heq := RicciFlow.Geometry.Metric.integral_core_test_transport (g s) ((A i).metric s)
      (A i).source (A i).target (A i).core ((A i).pullback s) hf hc (hm i him)
      (fun y => (A i).kernel ((A i).core z).val t y s)
    change (∫ y, (A i).kernel ((A i).core z).val t y s *
      ((Subtype.val : (A i).target → (A i).N).extend
        (fun y : (A i).target => f ((A i).core.symm y).val) 0) y
        ∂sliceVolume (A i).metric s) = _ at heq
    rw [heq, ← (A i).integral_pullbackKernel_mul_earlier_eq z s t f] at hh
    exact hh
  · have hz : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hm i him h))
    simp only [ClosedKernelCore.pullbackKernel, dite_eq_right hx, zero_mul, integral_zero,
      hz, sub_zero, abs_zero]
    exact mul_nonneg hD (sub_nonneg.mpr hst.le)

end RicciFlow.Analysis.Heat.Evolving
