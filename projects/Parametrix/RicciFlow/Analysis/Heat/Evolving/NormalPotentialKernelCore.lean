/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelCore
import RicciFlow.Analysis.Heat.Evolving.NormalKernelFunction
import RicciFlow.Analysis.Heat.Evolving.NormalKernelComposition
import RicciFlow.Analysis.Heat.Evolving.NormalKernelMass
import RicciFlow.Analysis.Heat.Evolving.NormalKernelSpatialSmooth
import RicciFlow.Analysis.Heat.Evolving.PotentialSolutionCongr

/-!
# The actual general-potential parametrix produces its classical kernel

The original corrected density represents the constructed continuous-data
solution. Nonnegativity, composition, genuine integrability and the actual
potential equation retain the original earlier and intermediate measures.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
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

/-- The actual general-potential kernel solves the original continuous-data
problem uniquely and converges uniformly to that data through positive gaps. -/
theorem NormalParametrixAtlas.kernelEvolution_potential_contract
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {N : ℕ}
    (hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {s : ℝ} (hs : s ∈ Icc a z) (hsz : s < z)
    (φ : M → ℝ) (hφ : Continuous φ) :
    IsPotentialHeatSolution g Q s z φ
        (kernelEvolution g (d.kernelFunction b q₀ g Q N a z) s φ) ∧
      (∀ u : ℝ → M → ℝ, IsPotentialHeatSolution g Q s z φ u → ∀ t ∈ Icc s z, ∀ x,
        u t x = kernelEvolution g (d.kernelFunction b q₀ g Q N a z) s φ t x) ∧
      TendstoUniformly
        (fun t x => kernelEvolution g (d.kernelFunction b q₀ g Q N a z) s φ t x)
        φ (𝓝[Ioc s z] s) := by
  have hcl := d.kernelEvolution_isPotentialHeatSolution b q₀ g hJ₀ hJ hg Q
    hQ hN hKJ hJJ₀ hs hsz φ hφ
  refine ⟨hcl, ?_, ?_⟩
  · intro u hu
    exact hu.unique hcl (hQ.continuousOn.mono (Set.prod_mono
      (fun _ ht => hJJ₀ (hKJ ⟨hs.1.trans ht.1, ht.2⟩)) Subset.rfl))
  · have hN₀ : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by linarith
    have hu := d.correctedKernel_uniform_initial b q₀ g hJ₀ hJ hg Q
      hQ hN₀ hKJ hJJ₀ hs hsz φ hφ
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [self_mem_nhdsWithin, (Metric.tendstoUniformly_iff.mp hu) ε hε] with t ht he
    intro x
    simpa only [kernelEvolution, ite_eq_right ht.1.ne', kernelFunction, sliceVolume] using he x


/-- One actual general-potential construction has every classical kernel
field on the original closed slab with its actual slice measures. -/
theorem NormalParametrixAtlas.kernelFunction_potential_core
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {N : ℕ}
    (hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    : IsClassicalPotentialKernelCore g Q a z
      (d.kernelFunction b q₀ g Q N a z) := by
  have hN₀ : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by linarith
  have hN' : (((0 : ℕ) + 2 : ℕ) : ℝ) <
      (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by simpa using hN
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t has hst htz
    exact d.correctedKernel_continuous_poles b q₀ g hJ₀ hJ hg Q
      hQ hN₀ hKJ hJJ₀ ⟨has, hst.le.trans htz⟩ ⟨has.trans hst.le, htz⟩ hst
  · intro s t has hst htz y
    exact d.correctedKernel_contMDiff_space b q₀ g hJ₀ hJ hg Q
      hQ hN hKJ hJJ₀ ⟨has, hst.le.trans htz⟩ ⟨has.trans hst.le, htz⟩ hst y
  · intro s t has hst htz x y
    exact d.correctedKernel_nonneg b q₀ g hJ₀ hJ hg Q
      hQ hN hKJ hJJ₀ ⟨has, hst.le.trans htz⟩ ⟨has.trans hst.le, htz⟩ hst y x
  · intro s t has hst htz x y
    have hd := (d.correctedKernel_classical b q₀ g hJ₀ hJ hg Q
      hQ hN' hKJ hJJ₀ ⟨has, hst.le.trans htz⟩ (hst.trans_le htz) y).2
      t ⟨hst, htz⟩ x
    exact hd
  · intro s t has hst htz x φ hφ
    exact (d.correctedKernel_represents_solution b q₀ g hJ₀ hJ hg Q
      hQ hN₀ hKJ hJJ₀ ⟨has, hst.le.trans htz⟩ ⟨has.trans hst.le, htz⟩
      hst φ hφ x).1
  · intro s t has hst htz y φ hφ
    change Integrable _ (riemannianVolumeMeasure (I := I) (M := M) (g t))
    exact ((d.correctedKernel_contMDiff_space b q₀ g hJ₀ hJ hg Q
      hQ hN hKJ hJJ₀ ⟨has, hst.le.trans htz⟩ ⟨has.trans hst.le, htz⟩
      hst y).continuous.mul hφ).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  · intro s r t has hsr hrt htz x y
    exact (d.correctedKernel_composition b q₀ g hJ₀ hJ hg Q
      hQ hN hKJ hJJ₀ ⟨has, (hsr.le.trans hrt.le).trans htz⟩
      ⟨has.trans hsr.le, hrt.le.trans htz⟩ ⟨has.trans (hsr.le.trans hrt.le), htz⟩ hsr hrt y x).2
  · intro s hs φ hφ
    exact (d.kernelEvolution_potential_contract b q₀ g hJ₀ hJ hg Q hQ hN hKJ hJJ₀
      ⟨hs.1, hs.2.le⟩ hs.2 φ hφ).1
  · intro s hs φ hφ
    exact (d.kernelEvolution_potential_contract b q₀ g hJ₀ hJ hg Q hQ hN hKJ hJJ₀
      ⟨hs.1, hs.2.le⟩ hs.2 φ hφ).2.1
  · intro s hs φ hφ
    exact (d.kernelEvolution_potential_contract b q₀ g hJ₀ hJ hg Q hQ hN hKJ hJJ₀
      ⟨hs.1, hs.2.le⟩ hs.2 φ hφ).2.2

end HeatParametrix
