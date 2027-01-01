/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.RetainedKernelTestLimits
import RicciFlow.Analysis.Heat.Evolving.RetainedKernelInitialEstimate
import RicciFlow.Analysis.Heat.Evolving.RetainedKernelAdjointEstimate

/-! # The same limit kernel inherits the uniform compact-data initial barrier -/
noncomputable section
open Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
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

/-- One constant controls the original test Laplacian, all sufficiently late
actual retained forward pairings and their same-kernel limit, uniformly in both times. -/
theorem exists_same_kernel_forward_test_bounds
    (hab : a < b) (hg : LocallySmoothOn g (Icc a b))
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (hcover : ∀ Q : Set M, IsCompact Q → ∃ n, ∀ i ≥ n, Q ⊆ interior (L i))
    (K : KernelFunction M)
    (hlim : TendstoLocallyUniformlyOn (fun i => kernelUncurry (A i).pullbackKernel)
      (kernelUncurry K) atTop (kernelDomain M a b))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f) :
    ∃ D : ℝ, 0 ≤ D ∧
      (∀ r ∈ Icc a b, ∀ x, |laplacian (LeviCivita (g r)) (g r) f x| ≤ D) ∧
      (∀ᶠ i in atTop, ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
        |(∫ y, (A i).pullbackKernel x t y s * f y
          ∂riemannianVolumeMeasure I M (g s)) - f x| ≤ D * (t - s)) ∧
      (∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
        |(∫ y, K x t y s * f y ∂riemannianVolumeMeasure I M (g s)) - f x| ≤ D * (t - s)) := by
  obtain ⟨P, hP, hLap⟩ := exists_uniform_abs_laplacian_bound_of_compact_test
    g isCompact_Icc (uniqueDiffOn_Icc hab) hg hf hc
  obtain ⟨Q, _, hQ⟩ := exists_retained_kernel_uniform_initial_estimate hab hg L A hcover hf hc
  let D := max P Q
  have hh : ∀ᶠ i in atTop, ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
      |(∫ y, (A i).pullbackKernel x t y s * f y
        ∂riemannianVolumeMeasure I M (g s)) - f x| ≤ D * (t - s) := by
    filter_upwards [hQ] with i hi
    intro s t has hst htb x
    exact (hi s t has hst htb x).trans
      (mul_le_mul_of_nonneg_right (le_max_right P Q) (sub_nonneg.mpr hst.le))
  refine ⟨D, hP.trans (le_max_left P Q),
    fun r hr x => (hLap r hr x).trans (le_max_left P Q), hh, ?_⟩
  intro s t has hst htb x
  have hi := retained_kernel_earlier_test_integral_tendsto L A K hlim has hst htb x hf.continuous hc
  exact le_of_tendsto ((hi.sub_const (f x)).abs) (hh.mono fun i hi => hi s t has hst htb x)

/-- One exact adjoint ODE barrier controls all sufficiently late retained
later-volume pairings and their actual same-kernel limit. -/
theorem exists_same_kernel_adjoint_test_bounds
    (hab : a < b) (hg : LocallySmoothOn g (Icc a b)) (hC : 0 ≤ C)
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (hcover : ∀ Q : Set M, IsCompact Q → ∃ n, ∀ i ≥ n, Q ⊆ interior (L i))
    (K : KernelFunction M)
    (hlim : TendstoLocallyUniformlyOn (fun i => kernelUncurry (A i).pullbackKernel)
      (kernelUncurry K) atTop (kernelDomain M a b))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f) :
    ∃ D : ℝ, 0 ≤ D ∧
      (∀ᶠ i in atTop, ∀ s t, a ≤ s → s < t → t ≤ b → ∀ y,
        |(∫ x, (A i).pullbackKernel x t y s * f x
          ∂riemannianVolumeMeasure I M (g t)) - f y| ≤
          RicciFlow.Analysis.ODE.initialBarrier C D 0 (t - s)) ∧
      (∀ s t, a ≤ s → s < t → t ≤ b → ∀ y,
        |(∫ x, K x t y s * f x ∂riemannianVolumeMeasure I M (g t)) - f y| ≤
          RicciFlow.Analysis.ODE.initialBarrier C D 0 (t - s)) := by
  obtain ⟨D, hD, hb⟩ := exists_retained_kernel_uniform_adjoint_estimate hab hg hC L A hcover hf hc
  refine ⟨D, hD, hb, ?_⟩
  intro s t has hst htb y
  have hi := retained_kernel_later_test_integral_tendsto L A K hlim has hst htb y hf.continuous hc
  exact le_of_tendsto ((hi.sub_const (f y)).abs) (hb.mono fun i hi => hi s t has hst htb y)

end RicciFlow.Analysis.Heat.Evolving
