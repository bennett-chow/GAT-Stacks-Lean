/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalContinuousDataInitial
import RicciFlow.Analysis.Manifold.ChartJetJointContinuity
import RicciFlow.Analysis.Heat.Evolving.PotentialSolution

/-!
# Uniqueness and order for the actual constructed solution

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

/-- The original constructed solution belongs to the natural actual
finite-regularity uniqueness class, including joint endpoint continuity. -/
theorem NormalParametrixAtlas.continuousDataSolution_isPotentialHeatSolution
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
      (fun t => d.continuousDataSolution b q₀ g Q N a z s t φ) := by
  have hN₀ : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by linarith
  obtain ⟨hS, hc, _⟩ := d.continuousDataSolution_initial_trace b q₀ g hJ₀ hJ hg Q hQ hN₀
    hKJ hJJ₀ hs hsz φ hφ
  have hcl := d.continuousDataSolution_classical b q₀ g hJ₀ hJ hg Q hQ
    (m := 0) (N := N) (by simpa using hN) hKJ hJJ₀ hs hsz φ hφ
  refine ⟨continuousOn_uncurry_of_finiteChartJetFamily d.cores d.cover 0 (Icc s z) _ hS hc,
    fun t ht => hcl.1 t ⟨ht.1, ht.2.le⟩, ?_, ?_⟩
  · intro t ht x
    exact (hcl.2 t ⟨ht.1, ht.2.le⟩ x).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  · intro x
    exact congrFun (d.continuousDataSolution_initial b q₀ g Q N a z s φ) x

/-- Every actual classical solution with the same continuous initial input
agrees with the original constructed solution throughout the closed interval. -/
theorem NormalParametrixAtlas.continuousDataSolution_unique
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
    (φ : M → ℝ) (hφ : Continuous φ)
    (u : ℝ → M → ℝ) (hu : IsPotentialHeatSolution g Q s z φ u) :
    ∀ t ∈ Icc s z, ∀ x, u t x = d.continuousDataSolution b q₀ g Q N a z s t φ x := by
  have hcl := d.continuousDataSolution_isPotentialHeatSolution b q₀ g hJ₀ hJ hg Q hQ hN
    hKJ hJJ₀ hs hsz φ hφ
  apply hu.unique hcl
  exact hQ.continuousOn.mono (Set.prod_mono
    ((Icc_subset_Icc hs.1 le_rfl).trans (hKJ.trans hJJ₀)) Subset.rfl)

/-- Nonnegative continuous input gives a nonnegative actual solution,
with no sign restriction on the smooth potential. -/
theorem NormalParametrixAtlas.continuousDataSolution_nonneg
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
    (φ : M → ℝ) (hφ : Continuous φ) (hφ₀ : ∀ x, 0 ≤ φ x) :
    ∀ t ∈ Icc s z, ∀ x, 0 ≤ d.continuousDataSolution b q₀ g Q N a z s t φ x := by
  have hcl := d.continuousDataSolution_isPotentialHeatSolution b q₀ g hJ₀ hJ hg Q hQ hN
    hKJ hJJ₀ hs hsz φ hφ
  exact hcl.nonneg (hQ.continuousOn.mono (Set.prod_mono
    ((Icc_subset_Icc hs.1 le_rfl).trans (hKJ.trans hJJ₀)) Subset.rfl)) hφ₀

end HeatParametrix
