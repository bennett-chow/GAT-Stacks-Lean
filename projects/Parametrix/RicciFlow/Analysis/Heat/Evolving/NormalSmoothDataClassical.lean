/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalSmoothDataInitial
import RicciFlow.Geometry.Operator.GeneratorJointContinuity
import RicciFlow.Analysis.Calculus.ClosedIntervalDerivative

/-!
# Actual initial-time PDE for finite-smooth data

For C2 initial data, the actual potential evolution has a jointly continuous
generator on the whole closed interval and satisfies the canonical equation
at both endpoints. No compatibility condition on the input is added.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Calculus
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

/-- The actual generator of the finite-smooth-data solution is jointly
continuous through the original initial and terminal endpoints. -/
theorem NormalParametrixAtlas.continuousDataSolution_closed_generator_continuous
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
    {s : ℝ} (hs : s ∈ Icc a z) (hsz : s < z) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) 2 φ) :
    ContinuousOn (fun p : ℝ × M => laplacianSubPotential (g p.1) (Q p.1)
      (d.continuousDataSolution b q₀ g Q N a z s p.1 φ) p.2) (Icc s z ×ˢ univ) := by
  obtain ⟨hS, hcS, _⟩ := d.continuousDataSolution_finite_initial_trace b q₀ g hJ₀ hJ hg Q hQ
    (m := 2) hN hKJ hJJ₀ hs hsz φ hφ
  have hsub : Icc s z ×ˢ (univ : Set M) ⊆ J₀ ×ˢ univ :=
    Set.prod_mono ((Icc_subset_Icc hs.1 le_rfl).trans (hKJ.trans hJJ₀)) Subset.rfl
  exact continuousOn_scalarGenerator_of_chart_observations g Q (hg.mono hsub)
    (hQ.mono hsub) d.cores d.cover
    (fun t => d.continuousDataSolution b q₀ g Q N a z s t φ) hS hcS

/-- C2 initial data give the actual canonical PDE at every time in the
original closed interval, including its initial right derivative, and each
pointwise time curve is C1 there. -/
theorem NormalParametrixAtlas.continuousDataSolution_closed_classical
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
    {s : ℝ} (hs : s ∈ Icc a z) (hsz : s < z) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) 2 φ) :
    (∀ t ∈ Icc s z, ∀ x : M,
      HasDerivWithinAt (fun r => d.continuousDataSolution b q₀ g Q N a z s r φ x)
        (laplacianSubPotential (g t) (Q t)
          (d.continuousDataSolution b q₀ g Q N a z s t φ) x) (Icc s z) t) ∧
      ∀ x : M, ContDiffOn ℝ 1
        (fun r => d.continuousDataSolution b q₀ g Q N a z s r φ x) (Icc s z) := by
  have hcl := d.continuousDataSolution_isPotentialHeatSolution b q₀ g hJ₀ hJ hg Q hQ hN
    hKJ hJJ₀ hs hsz φ hφ.continuous
  have hgen := d.continuousDataSolution_closed_generator_continuous b q₀ g hJ₀ hJ hg Q hQ hN
    hKJ hJJ₀ hs hsz φ hφ
  have hc (x : M) : ContinuousOn
      (fun r => d.continuousDataSolution b q₀ g Q N a z s r φ x) (Icc s z) :=
    hcl.continuous.comp (f := fun r : ℝ => (r, x))
      (continuousOn_id.prodMk continuousOn_const)
      (fun r hr => ⟨hr, mem_univ x⟩)
  have hc' (x : M) : ContinuousOn (fun r => laplacianSubPotential (g r) (Q r)
      (d.continuousDataSolution b q₀ g Q N a z s r φ) x) (Icc s z) :=
    hgen.comp (f := fun r : ℝ => (r, x))
      (continuousOn_id.prodMk continuousOn_const) (fun r hr => ⟨hr, mem_univ x⟩)
  exact ⟨fun t ht x => hasDerivWithinAt_Icc_of_continuous_derivative hsz (hc x) (hc' x)
      (fun r hr => hcl.equation r hr x) t ht,
    fun x => contDiffOn_one_Icc_of_continuous_derivative hsz (hc x) (hc' x)
      (fun r hr => hcl.equation r hr x)⟩

/-- The genuine initial right derivative equals the canonical generator of
the original input, with the original metric and potential at that time. -/
theorem NormalParametrixAtlas.continuousDataSolution_initial_derivative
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
    {s : ℝ} (hs : s ∈ Icc a z) (hsz : s < z) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) 2 φ) :
    ∀ x : M, HasDerivWithinAt
      (fun r => d.continuousDataSolution b q₀ g Q N a z s r φ x)
      (laplacianSubPotential (g s) (Q s) φ x) (Icc s z) s := by
  intro x
  have hh := (d.continuousDataSolution_closed_classical b q₀ g hJ₀ hJ hg Q hQ hN
    hKJ hJJ₀ hs hsz φ hφ).1 s ⟨le_rfl, hsz.le⟩ x
  simpa only [d.continuousDataSolution_initial b q₀ g Q N a z s φ] using hh

end HeatParametrix
