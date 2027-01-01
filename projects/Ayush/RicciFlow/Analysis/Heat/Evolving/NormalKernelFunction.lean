/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalKernelInitialTrace
import RicciFlow.Analysis.Heat.Evolving.NormalKernelSpatialSmooth
import RicciFlow.Analysis.Heat.Evolving.PotentialSolutionCongr

/-!
# The actual kernel in the original KernelFoundations consumer interface

The actual corrected kernel represents the constructed continuous-data
solution at every positive time gap. The original earlier slice volume and
original Volterra correction are retained throughout the actual integrals.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving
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

/-- The original corrected density in the original public kernel argument
order: later output, later time, earlier pole, earlier time. -/
def NormalParametrixAtlas.kernelFunction
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (Q : ℝ → M → ℝ) {J₀ J : Set ℝ} (d : NormalParametrixAtlas b g Q J₀ J)
    (N : ℕ) (a z : ℝ) : KernelFunction M :=
  fun x t y s => d.correctedKernel b q₀ g Q N a z s (t, y, x)

/-- The original public identity-extended kernel evolution is exactly
the constructed solution on its original closed interval. -/
theorem NormalParametrixAtlas.kernelEvolution_eq_solution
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
    {s t : ℝ} (hs : s ∈ Icc a z) (ht : t ∈ Icc s z)
    (φ : M → ℝ) (hφ : Continuous φ) (x : M) :
    kernelEvolution g (d.kernelFunction b q₀ g Q N a z) s φ t x =
      d.continuousDataSolution b q₀ g Q N a z s t φ x := by
  by_cases he : t = s
  · subst t
    rw [kernelEvolution_self]
    exact (congrFun (d.continuousDataSolution_initial b q₀ g Q N a z s φ) x).symm
  · rw [kernelEvolution, ite_eq_right he]
    exact (d.correctedKernel_represents_solution b q₀ g hJ₀ hJ hg Q hQ hN hKJ hJJ₀ hs
      ⟨hs.1.trans ht.1, ht.2⟩ (lt_of_le_of_ne ht.1 (Ne.symm he)) φ hφ x).2.symm

/-- The original public kernel evolution solves the actual potential
initial-value problem in the finite-regularity uniqueness class. -/
theorem NormalParametrixAtlas.kernelEvolution_isPotentialHeatSolution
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
      (kernelEvolution g (d.kernelFunction b q₀ g Q N a z) s φ) := by
  have hcl := d.continuousDataSolution_isPotentialHeatSolution b q₀ g hJ₀ hJ hg Q hQ hN
    hKJ hJJ₀ hs hsz φ hφ
  apply hcl.congr hsz.le
  intro t ht x
  exact d.kernelEvolution_eq_solution b q₀ g hJ₀ hJ hg Q hQ (by linarith) hKJ hJJ₀ hs ht φ hφ x

/-- The actual zero-potential kernel satisfies the original public
continuous-data solution, uniqueness and uniform-initial contracts. These
are exact fields of the existing endpoint; full kernel existence additionally
requires the other original fields. -/
theorem NormalParametrixAtlas.kernelEvolution_heat_contract
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g (fun _ _ => 0) J₀ J) {N : ℕ}
    (hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {s : ℝ} (hs : s ∈ Icc a z) (hsz : s < z)
    (φ : M → ℝ) (hφ : Continuous φ) :
    IsHeatSolution g s z φ
        (kernelEvolution g (d.kernelFunction b q₀ g (fun _ _ => 0) N a z) s φ) ∧
      (∀ u : ℝ → M → ℝ, IsHeatSolution g s z φ u → ∀ t ∈ Icc s z, ∀ x,
        u t x = kernelEvolution g (d.kernelFunction b q₀ g (fun _ _ => 0) N a z) s φ t x) ∧
      TendstoUniformly
        (fun t x => kernelEvolution g (d.kernelFunction b q₀ g (fun _ _ => 0) N a z) s φ t x)
        φ (𝓝[Ioc s z] s) := by
  have hcl := d.kernelEvolution_isPotentialHeatSolution b q₀ g hJ₀ hJ hg (fun _ _ => 0)
    contMDiffOn_const hN hKJ hJJ₀ hs hsz φ hφ
  refine ⟨(isHeatSolution_iff_potential_zero g s z φ _).mpr hcl, ?_, ?_⟩
  · intro u hu
    exact ((isHeatSolution_iff_potential_zero g s z φ u).mp hu).unique hcl continuousOn_const
  · have hN₀ : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by linarith
    have hu := d.correctedKernel_uniform_initial b q₀ g hJ₀ hJ hg (fun _ _ => 0)
      contMDiffOn_const hN₀ hKJ hJJ₀ hs hsz φ hφ
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [self_mem_nhdsWithin, (Metric.tendstoUniformly_iff.mp hu) ε hε] with t ht he
    intro x
    simpa only [kernelEvolution, ite_eq_right ht.1.ne', kernelFunction, sliceVolume] using he x

end HeatParametrix
