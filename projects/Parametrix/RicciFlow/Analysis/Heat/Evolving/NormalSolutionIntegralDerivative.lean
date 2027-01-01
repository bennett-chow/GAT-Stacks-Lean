/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalGeneratorContinuity
import RicciFlow.Analysis.Heat.Evolving.NormalKernelSpatialSmooth
import RicciFlow.Analysis.Parabolic.FiniteAdjointPairing

/-!
# Actual mass variation of the constructed potential solution

The genuine changing-volume integral of the original continuous-data solution
has derivative given by the volume rate minus the potential. All scalar
regularity inputs come from the actual construction.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open RicciFlow.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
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

/-- The actual total mass of the constructed potential evolution has the
genuine moving-volume derivative. The proof uses only the already constructed
finite time regularity, not an unproved joint-smooth solution hypothesis. -/
theorem NormalParametrixAtlas.continuousDataSolution_integral_hasDerivAt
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
    {s : ℝ} (hs : s ∈ Icc a z) (hsz : s < z) (φ : M → ℝ) (hφ : Continuous φ)
    {t : ℝ} (ht : t ∈ Ioo s z) :
    HasDerivAt (fun r => ∫ x, d.continuousDataSolution b q₀ g Q N a z s r φ x
        ∂riemannianVolumeMeasure (I := I) (M := M) (g r))
      (∫ x, ((1 / 2) * traceTimeDerivMetric I g t x - Q t x) *
        d.continuousDataSolution b q₀ g Q N a z s t φ x
        ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) t := by
  let u := fun r => d.continuousDataSolution b q₀ g Q N a z s r φ
  let du := fun r => laplacianSubPotential (g r) (Q r) (u r)
  have hcl := d.continuousDataSolution_isPotentialHeatSolution b q₀ g hJ₀ hJ hg Q hQ hN
    hKJ hJJ₀ hs hsz φ hφ
  have hdu := d.continuousDataSolution_generator_continuous b q₀ g hJ₀ hJ hg Q hQ hN
    hKJ hJJ₀ hs hsz φ hφ
  have hsub : Ioo s z ×ˢ (univ : Set M) ⊆ J₀ ×ˢ univ :=
    Set.prod_mono (fun r hr => hJJ₀ (hKJ ⟨hs.1.trans hr.1.le, hr.2.le⟩)) Subset.rfl
  have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    d.continuousDataSolution_contMDiff_space b q₀ g hJ₀ hJ hg Q hQ hN hKJ hJJ₀ hs
      ⟨hs.1.trans ht.1.le, ht.2.le⟩ ht.1 φ hφ
  have hp := heat_adjoint_pairing_hasDerivAt_finite g isOpen_Ioo (hg.mono hsub)
    u (fun _ _ => 1) du (fun _ _ => 0)
    (hcl.continuous.mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)) continuousOn_const
    (hdu.mono (Set.prod_mono Ioo_subset_Ioc_self Subset.rfl)) continuousOn_const
    hcl.equation (fun r _ _ => hasDerivAt_const r (1 : ℝ)) ht hsm contMDiff_const
  simp only [mul_one] at hp
  apply hp.congr_deriv
  apply integral_congr_ae
  filter_upwards with x
  rw [laplacian_const (LeviCivita (g t)) (g t) 1 x]
  dsimp only [du, laplacianSubPotential, u]
  ring

end HeatParametrix
