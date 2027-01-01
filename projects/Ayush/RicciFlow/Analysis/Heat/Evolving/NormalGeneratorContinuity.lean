/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalSolutionObservations
import RicciFlow.Analysis.Heat.Evolving.NormalKernelSmoothObservations
import RicciFlow.Geometry.Operator.GeneratorJointContinuity

/-!
# Joint continuity of the actual constructed PDE right-hand sides

The same original continuous-data solution and fixed-pole kernel have jointly
continuous canonical generators at positive times, including the terminal
endpoint in the original within-set topology.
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

/-- The actual PDE right-hand side of the continuous-data solution is
jointly continuous through the terminal endpoint at every positive time. -/
theorem NormalParametrixAtlas.continuousDataSolution_generator_continuous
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
    ContinuousOn (fun p : ℝ × M => laplacianSubPotential (g p.1) (Q p.1)
      (d.continuousDataSolution b q₀ g Q N a z s p.1 φ) p.2) (Ioc s z ×ˢ univ) := by
  obtain ⟨hS, hcS, _⟩ := d.continuousDataSolution_chart_classical_all_orders b q₀ g hJ₀ hJ hg Q hQ
    (m := 0) hN hKJ hJJ₀ hs hsz φ hφ
  have hsub : Icc s z ×ˢ (univ : Set M) ⊆ J₀ ×ˢ univ :=
    Set.prod_mono ((Icc_subset_Icc hs.1 le_rfl).trans (hKJ.trans hJJ₀)) Subset.rfl
  exact continuousOn_scalarGenerator_of_positive_chart_observations g Q (hg.mono hsub)
    (hQ.mono hsub) d.cores d.cover
    (fun t => d.continuousDataSolution b q₀ g Q N a z s t φ) hS hcS

/-- The actual PDE right-hand side of the fixed-pole corrected kernel is
jointly continuous through the original terminal endpoint at positive gaps. -/
theorem NormalParametrixAtlas.correctedKernel_generator_continuous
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
    ContinuousOn (fun p : ℝ × M => laplacianSubPotential (g p.1) (Q p.1)
      (fun x => d.correctedKernel b q₀ g Q N a z s (p.1, y, x)) p.2) (Ioc s z ×ˢ univ) := by
  obtain ⟨hS, hcS, _⟩ := d.correctedKernel_chart_classical_all_orders b q₀ g hJ₀ hJ hg Q hQ
    (m := 0) hN hKJ hJJ₀ hs hsz y
  have hsub : Icc s z ×ˢ (univ : Set M) ⊆ J₀ ×ˢ univ :=
    Set.prod_mono ((Icc_subset_Icc hs.1 le_rfl).trans (hKJ.trans hJJ₀)) Subset.rfl
  exact continuousOn_scalarGenerator_of_positive_chart_observations g Q (hg.mono hsub)
    (hQ.mono hsub) d.cores d.cover
    (fun t x => d.correctedKernel b q₀ g Q N a z s (t, y, x)) hS hcS

end HeatParametrix
