/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalSmoothDataInitial
import RicciFlow.Analysis.Heat.Evolving.NormalGeneratorContinuity
import RicciFlow.Analysis.Heat.Evolving.NormalKernelSpatialSmooth
import RicciFlow.Geometry.Operator.PotentialSpatialJetBootstrap

/-!
# Joint spacetime smoothness of the actual constructed solutions

The actual canonical spatial-jet bootstrap gives joint smoothness through
the initial time for smooth input and at every positive time for continuous
input. Fixed-pole corrected kernels are jointly smooth in later time and space.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open RicciFlow.Geometry.Operator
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

/-- Smooth input gives full joint spacetime smoothness of the same original
constructed solution on its full closed time interval. -/
theorem NormalParametrixAtlas.continuousDataSolution_contMDiffOn_closed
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
    {s : ℝ} (hs : s ∈ Icc a z) (hsz : s < z) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => d.continuousDataSolution b q₀ g Q N a z s p.1 φ p.2)
      (Icc s z ×ˢ univ) := by
  let u := fun t => d.continuousDataSolution b q₀ g Q N a z s t φ
  have hsm (t : ℝ) (ht : t ∈ Icc s z) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) := by
    rw [contMDiff_infty]
    intro m
    obtain ⟨hS, _, _⟩ := d.continuousDataSolution_smooth_initial_trace b q₀ g hJ₀ hJ hg Q hQ
      (m := m) hN hKJ hJJ₀ hs hsz φ hφ
    exact hS t ht
  have hc (m : ℕ) : ContinuousOn (finiteChartJetFamily d.cores m (Icc s z) u
      (fun t ht => (hsm t ht).of_le (by simp))) (Icc s z) := by
    obtain ⟨_, hcS, _⟩ := d.continuousDataSolution_smooth_initial_trace b q₀ g hJ₀ hJ hg Q hQ
      (m := m) hN hKJ hJJ₀ hs hsz φ hφ
    exact hcS
  have hcl := d.continuousDataSolution_isPotentialHeatSolution b q₀ g hJ₀ hJ hg Q hQ hN
    hKJ hJJ₀ hs hsz φ hφ.continuous
  exact contMDiffOn_of_potential_equation_spatial_observations g Q hJ₀ hg hQ hsz
    ((Icc_subset_Icc hs.1 le_rfl).trans (hKJ.trans hJJ₀)) d.cores d.cover u hsm hc hcl.equation

/-- Continuous input gives full joint spacetime smoothness at every positive
time, including the original terminal endpoint in the within-set sense. -/
theorem NormalParametrixAtlas.continuousDataSolution_contMDiffOn_positive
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
    {s : ℝ} (hs : s ∈ Icc a z) (hsz : s < z) (φ : M → ℝ) (hφ : Continuous φ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => d.continuousDataSolution b q₀ g Q N a z s p.1 φ p.2)
      (Ioc s z ×ˢ univ) := by
  let u := fun t => d.continuousDataSolution b q₀ g Q N a z s t φ
  have hsm (t : ℝ) (ht : t ∈ Ioc s z) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    d.continuousDataSolution_contMDiff_space b q₀ g hJ₀ hJ hg Q hQ hN hKJ hJJ₀ hs
      ⟨hs.1.trans ht.1.le, ht.2⟩ ht.1 φ hφ
  have hc (m : ℕ) : ContinuousOn (finiteChartJetFamily d.cores m (Ioc s z) u
      (fun t ht => (hsm t ht).of_le (by simp))) (Ioc s z) := by
    obtain ⟨hS, hcS, _⟩ := d.continuousDataSolution_chart_classical_all_orders
      b q₀ g hJ₀ hJ hg Q hQ (m := m) hN hKJ hJJ₀ hs hsz φ hφ
    have hh := (finiteChartJetRestrict d.cores (show m ≤ m + 2 by omega)).continuous
      |>.comp_continuousOn hcS
    apply hh.congr
    intro t ht
    dsimp only [Function.comp_def]
    rw [finiteChartJetFamily_eq d.cores (m + 2) (Ioc s z) _ hS ht (hS t ht)]
    exact (finiteChartJetFamily_eq d.cores m (Ioc s z) u _ ht
      ((hsm t ht).of_le (by simp))).trans
      (finiteChartJetRestrict_observation d.cores (show m ≤ m + 2 by omega) _
        ((hsm t ht).of_le (by simp)) (hS t ht)).symm
  have hcl := d.continuousDataSolution_isPotentialHeatSolution b q₀ g hJ₀ hJ hg Q hQ hN
    hKJ hJJ₀ hs hsz φ hφ
  exact contMDiffOn_of_potential_equation_positive_spatial_observations g Q hJ₀ hg hQ
    ((Icc_subset_Icc hs.1 le_rfl).trans (hKJ.trans hJJ₀)) d.cores d.cover u hsm hc hcl.equation

/-- The actual fixed-pole corrected kernel is jointly smooth in later time
and space on its whole positive-gap slab, including its terminal endpoint. -/
theorem NormalParametrixAtlas.correctedKernel_contMDiffOn_fixed_pole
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
    {s : ℝ} (hs : s ∈ Icc a z) (hsz : s < z) (y : M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => d.correctedKernel b q₀ g Q N a z s (p.1, y, p.2))
      (Ioc s z ×ˢ univ) := by
  let u := fun t x => d.correctedKernel b q₀ g Q N a z s (t, y, x)
  have hsm (t : ℝ) (ht : t ∈ Ioc s z) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    d.correctedKernel_contMDiff_space b q₀ g hJ₀ hJ hg Q hQ hN hKJ hJJ₀ hs
      ⟨hs.1.trans ht.1.le, ht.2⟩ ht.1 y
  have hc (m : ℕ) : ContinuousOn (finiteChartJetFamily d.cores m (Ioc s z) u
      (fun t ht => (hsm t ht).of_le (by simp))) (Ioc s z) := by
    obtain ⟨hS, hcS, _⟩ := d.correctedKernel_chart_classical_all_orders
      b q₀ g hJ₀ hJ hg Q hQ (m := m) hN hKJ hJJ₀ hs hsz y
    have hh := (finiteChartJetRestrict d.cores (show m ≤ m + 2 by omega)).continuous
      |>.comp_continuousOn hcS
    apply hh.congr
    intro t ht
    dsimp only [Function.comp_def]
    rw [finiteChartJetFamily_eq d.cores (m + 2) (Ioc s z) _ hS ht (hS t ht)]
    exact (finiteChartJetFamily_eq d.cores m (Ioc s z) u _ ht
      ((hsm t ht).of_le (by simp))).trans
      (finiteChartJetRestrict_observation d.cores (show m ≤ m + 2 by omega) _
        ((hsm t ht).of_le (by simp)) (hS t ht)).symm
  apply contMDiffOn_of_potential_equation_positive_spatial_observations g Q hJ₀ hg hQ
    ((Icc_subset_Icc hs.1 le_rfl).trans (hKJ.trans hJJ₀)) d.cores d.cover u hsm hc
  intro t ht x
  have hh := (d.correctedKernel_classical b q₀ g hJ₀ hJ hg Q hQ (m := 0) hN
    hKJ hJJ₀ hs hsz y).2 t ⟨ht.1, ht.2.le⟩ x
  exact hh.hasDerivAt (Icc_mem_nhds ht.1 ht.2)

end HeatParametrix
