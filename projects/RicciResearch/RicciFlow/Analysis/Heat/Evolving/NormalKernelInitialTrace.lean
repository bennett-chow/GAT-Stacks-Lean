/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalKernelRepresentation
import RicciFlow.Analysis.Manifold.ChartJetUniformConvergence

/-!
# Genuine uniform initial convergence of the corrected kernel

The actual corrected kernel represents the constructed continuous-data
solution at every positive time gap. The original earlier slice volume and
original Volterra correction are retained throughout the actual integrals.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedAddCommGroup (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance
private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedSpace ℝ (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance

/-- Integrating the original corrected kernel against any continuous input
converges uniformly on the original manifold to that input, through positive
time gaps. No equal-time kernel density is assigned or used. -/
theorem NormalParametrixAtlas.correctedKernel_uniform_initial
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {N : ℕ}
    (hN : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {s : ℝ} (hs : s ∈ Icc a z) (hsz : s < z)
    (φ : M → ℝ) (hφ : Continuous φ) :
    TendstoUniformly (fun t x => ∫ y,
      d.correctedKernel b q₀ g Q N a z s (t, y, x) * φ y
        ∂riemannianVolumeMeasure (I := I) (M := M) (g s)) φ (𝓝[Ioc s z] s) := by
  obtain ⟨hS, _, hlim⟩ := d.continuousDataSolution_initial_trace b q₀ g hJ₀ hJ hg Q hQ hN
    hKJ hJJ₀ hs hsz φ hφ
  have hu := tendstoUniformly_of_finiteChartJetFamily d.cores d.cover 0 (Icc s z)
    (fun t => d.continuousDataSolution b q₀ g Q N a z s t φ) hS φ
    (contMDiff_zero_iff.mpr hφ) (𝓝[Icc s z] s) self_mem_nhdsWithin hlim
  have hu' : TendstoUniformly (fun t => d.continuousDataSolution b q₀ g Q N a z s t φ)
      φ (𝓝[Ioc s z] s) := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    exact ((Metric.tendstoUniformly_iff.mp hu) ε hε).filter_mono
      (nhdsWithin_mono s (show Ioc s z ⊆ Icc s z from Ioc_subset_Icc_self))
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, (Metric.tendstoUniformly_iff.mp hu') ε hε] with t ht he
  intro x
  rw [← (d.correctedKernel_represents_solution b q₀ g hJ₀ hJ hg Q hQ hN hKJ hJJ₀ hs
    ⟨hs.1.trans ht.1.le, ht.2⟩ ht.1 φ hφ x).2]
  exact he x

end HeatParametrix
