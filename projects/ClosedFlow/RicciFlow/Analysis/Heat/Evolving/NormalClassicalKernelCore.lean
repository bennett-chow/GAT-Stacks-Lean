/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCore
import RicciFlow.Analysis.Heat.Evolving.NormalKernelFunction
import RicciFlow.Analysis.Heat.Evolving.NormalKernelComposition
import RicciFlow.Analysis.Heat.Evolving.NormalKernelMass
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

/-- One actual zero-potential construction has every field of the proved
classical core, on the original closed slab with its original slice measures. -/
theorem NormalParametrixAtlas.kernelFunction_classical_core
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g (fun _ _ => 0) J₀ J) {N : ℕ}
    (hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    : IsClassicalHeatKernelCore g a z
      (d.kernelFunction b q₀ g (fun _ _ => 0) N a z) := by
  have hN₀ : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by linarith
  have hN' : (((0 : ℕ) + 2 : ℕ) : ℝ) <
      (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by simpa using hN
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t has hst htz
    exact d.correctedKernel_continuous_poles b q₀ g hJ₀ hJ hg (fun _ _ => 0)
      contMDiffOn_const hN₀ hKJ hJJ₀ ⟨has, hst.le.trans htz⟩ ⟨has.trans hst.le, htz⟩ hst
  · intro s t has hst htz y
    exact d.correctedKernel_contMDiff_space b q₀ g hJ₀ hJ hg (fun _ _ => 0)
      contMDiffOn_const hN hKJ hJJ₀ ⟨has, hst.le.trans htz⟩ ⟨has.trans hst.le, htz⟩ hst y
  · intro s t has hst htz x y
    exact d.correctedKernel_nonneg b q₀ g hJ₀ hJ hg (fun _ _ => 0)
      contMDiffOn_const hN hKJ hJJ₀ ⟨has, hst.le.trans htz⟩ ⟨has.trans hst.le, htz⟩ hst y x
  · intro s t has hst htz x y
    have hd := (d.correctedKernel_classical b q₀ g hJ₀ hJ hg (fun _ _ => 0)
      contMDiffOn_const hN' hKJ hJJ₀ ⟨has, hst.le.trans htz⟩ (hst.trans_le htz) y).2
      t ⟨hst, htz⟩ x
    simpa only [kernelFunction, laplacianSubPotential, sliceLaplacian, zero_mul, sub_zero] using hd
  · intro s t has hst htz x φ hφ
    exact (d.correctedKernel_represents_solution b q₀ g hJ₀ hJ hg (fun _ _ => 0)
      contMDiffOn_const hN₀ hKJ hJJ₀ ⟨has, hst.le.trans htz⟩ ⟨has.trans hst.le, htz⟩
      hst φ hφ x).1
  · intro s t has hst htz y φ hφ
    change Integrable _ (riemannianVolumeMeasure (I := I) (M := M) (g t))
    exact ((d.correctedKernel_contMDiff_space b q₀ g hJ₀ hJ hg (fun _ _ => 0)
      contMDiffOn_const hN hKJ hJJ₀ ⟨has, hst.le.trans htz⟩ ⟨has.trans hst.le, htz⟩
      hst y).continuous.mul hφ).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  · intro s t has hst htz x
    have hm := d.correctedKernel_mass_constant_potential b q₀ g hJ₀ hJ hg 0 hN hKJ hJJ₀
      ⟨has, hst.le.trans htz⟩ ⟨has.trans hst.le, htz⟩ hst x
    simpa only [kernelFunction, sliceVolume, neg_zero, zero_mul, Real.exp_zero] using hm
  · intro s r t has hsr hrt htz x y
    exact (d.correctedKernel_composition b q₀ g hJ₀ hJ hg (fun _ _ => 0)
      contMDiffOn_const hN hKJ hJJ₀ ⟨has, (hsr.le.trans hrt.le).trans htz⟩
      ⟨has.trans hsr.le, hrt.le.trans htz⟩ ⟨has.trans (hsr.le.trans hrt.le), htz⟩ hsr hrt y x).2
  · intro s hs φ hφ
    exact (d.kernelEvolution_heat_contract b q₀ g hJ₀ hJ hg hN hKJ hJJ₀
      ⟨hs.1, hs.2.le⟩ hs.2 φ hφ).1
  · intro s hs φ hφ
    exact (d.kernelEvolution_heat_contract b q₀ g hJ₀ hJ hg hN hKJ hJJ₀
      ⟨hs.1, hs.2.le⟩ hs.2 φ hφ).2.1
  · intro s hs φ hφ
    exact (d.kernelEvolution_heat_contract b q₀ g hJ₀ hJ hg hN hKJ hJJ₀
      ⟨hs.1, hs.2.le⟩ hs.2 φ hφ).2.2

end HeatParametrix
