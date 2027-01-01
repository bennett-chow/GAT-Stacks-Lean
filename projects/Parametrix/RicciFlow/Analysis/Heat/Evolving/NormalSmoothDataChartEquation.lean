/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalSmoothDataInitial
import RicciFlow.Geometry.Operator.GeneratorChartFamily
import RicciFlow.Analysis.Manifold.ChartJetTimePrimitive
import RicciFlow.Analysis.Calculus.ClosedIntervalDerivative

/-!
# Every finite spatial observation of the actual smooth-data equation

One fixed original classical solution with smooth input is C1 in every
finite spatial observation space through both time endpoints. The genuine
Banach derivative is its canonical generator observed in that same space.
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

/-- One fixed original smooth-data solution is C1 in every finite spatial
observation norm. Its actual derivative is the actual canonical generator,
including the original initial and terminal endpoints. -/
theorem NormalParametrixAtlas.continuousDataSolution_smooth_closed_chart_equation
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {m N : ℕ}
    (hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {s : ℝ} (hs : s ∈ Icc a z) (hsz : s < z) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) :
    ∃ hS : ∀ t ∈ Icc s z, ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ)
        (d.continuousDataSolution b q₀ g Q N a z s t φ),
      ContinuousOn (finiteChartJetFamily d.cores (m + 2) (Icc s z)
        (fun t => d.continuousDataSolution b q₀ g Q N a z s t φ) hS) (Icc s z) ∧
      ∃ hA : ∀ t ∈ Icc s z, ContMDiff I 𝓘(ℝ, ℝ) m
        (laplacianSubPotential (g t) (Q t) (d.continuousDataSolution b q₀ g Q N a z s t φ)),
        ContinuousOn (finiteChartJetFamily d.cores m (Icc s z)
          (fun t => laplacianSubPotential (g t) (Q t)
            (d.continuousDataSolution b q₀ g Q N a z s t φ)) hA) (Icc s z) ∧
        ContDiffOn ℝ 1 (finiteChartJetFamily d.cores m (Icc s z)
          (fun t => d.continuousDataSolution b q₀ g Q N a z s t φ)
          (fun t ht => (hS t ht).of_le (by simp))) (Icc s z) ∧
        ∀ t, ∀ ht : t ∈ Icc s z,
          HasDerivWithinAt (finiteChartJetFamily d.cores m (Icc s z)
            (fun t => d.continuousDataSolution b q₀ g Q N a z s t φ)
            (fun t ht => (hS t ht).of_le (by simp)))
            (finiteChartJetObservation d.cores m _ (hA t ht)) (Icc s z) t := by
  let u := fun t => d.continuousDataSolution b q₀ g Q N a z s t φ
  obtain ⟨hS, hcS, _⟩ := d.continuousDataSolution_smooth_initial_trace b q₀ g hJ₀ hJ hg Q hQ
    (m := m + 2) hN hKJ hJJ₀ hs hsz φ hφ
  have hsub : Icc s z ×ˢ (univ : Set M) ⊆ J₀ ×ˢ univ :=
    Set.prod_mono ((Icc_subset_Icc hs.1 le_rfl).trans (hKJ.trans hJJ₀)) Subset.rfl
  obtain ⟨hA, hcA⟩ := continuousOn_scalarGenerator_chart_family g Q (hg.mono hsub)
    (hQ.mono hsub) d.cores m u hS hcS
  have hSm (t : ℝ) (ht : t ∈ Icc s z) : ContMDiff I 𝓘(ℝ, ℝ) m (u t) :=
    (hS t ht).of_le (by simp)
  have hcSm : ContinuousOn (finiteChartJetFamily d.cores m (Icc s z) u hSm) (Icc s z) := by
    have hh := (finiteChartJetRestrict d.cores (show m ≤ m + 2 by omega)).continuous
      |>.comp_continuousOn hcS
    apply hh.congr
    intro t ht
    dsimp only [Function.comp_def]
    rw [finiteChartJetFamily_eq d.cores (m + 2) (Icc s z) _ hS ht (hS t ht)]
    exact (finiteChartJetFamily_eq d.cores m (Icc s z) u hSm ht (hSm t ht)).trans
      (finiteChartJetRestrict_observation d.cores (show m ≤ m + 2 by omega) _
        (hSm t ht) (hS t ht)).symm
  have hcl := d.continuousDataSolution_isPotentialHeatSolution b q₀ g hJ₀ hJ hg Q hQ hN
    hKJ hJJ₀ hs hsz φ hφ.continuous
  obtain ⟨hC1, hd⟩ := finiteChartJetFamily_C1_of_pointwise_derivative d.cores d.cover m hsz
    u (fun t => laplacianSubPotential (g t) (Q t) (u t)) hSm hA hcSm hcA hcl.equation
  exact ⟨hS, hcS, hA, hcA, hC1, hd⟩

end HeatParametrix
