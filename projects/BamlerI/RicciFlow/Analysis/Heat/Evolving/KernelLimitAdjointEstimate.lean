/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.RetainedKernelTestLimits
import RicciFlow.Analysis.Heat.Evolving.RetainedKernelAdjointEstimate

/-! # The same limit kernel inherits the uniform compact-data initial barrier -/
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

/-- The actual same kernel limit inherits one original compact-data adjoint ODE
adjoint bound, uniformly over all original initial times, later times and points. -/
theorem exists_kernel_limit_uniform_adjoint_estimate
    (hab : a < b) (hg : LocallySmoothOn g (Icc a b)) (hC : 0 ≤ C)
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (hcover : ∀ Q : Set M, IsCompact Q → ∃ n, ∀ i ≥ n, Q ⊆ interior (L i))
    (K : KernelFunction M)
    (hlim : TendstoLocallyUniformlyOn (fun i => kernelUncurry (A i).pullbackKernel)
      (kernelUncurry K) atTop (kernelDomain M a b))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
      |(∫ y, K y t x s * f y ∂riemannianVolumeMeasure I M (g t)) - f x| ≤
        RicciFlow.Analysis.ODE.initialBarrier C D 0 (t - s) := by
  obtain ⟨D, hD, hbound⟩ :=
    exists_retained_kernel_uniform_adjoint_estimate hab hg hC L A hcover hf hc
  refine ⟨D, hD, ?_⟩
  intro s t has hst htb x
  have hI := retained_kernel_later_test_integral_tendsto L A K hlim has hst htb x hf.continuous hc
  exact le_of_tendsto ((hI.sub_const (f x)).abs)
    (hbound.mono fun i hi => hi s t has hst htb x)

end RicciFlow.Analysis.Heat.Evolving
