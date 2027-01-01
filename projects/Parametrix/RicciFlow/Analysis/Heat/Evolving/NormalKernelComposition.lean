/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalKernelCanonicity
import RicciFlow.Analysis.Heat.Evolving.NormalCorrectedKernelTime

/-!
# Actual corrected-kernel composition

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

/-- Composition holds for the original corrected kernel with the actual
intermediate Riemannian volume. Integrability of the original convolution is
proved as part of the conclusion. -/
theorem NormalParametrixAtlas.correctedKernel_composition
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
    {s r t : ℝ} (hs : s ∈ Icc a z) (hr : r ∈ Icc a z) (ht : t ∈ Icc a z)
    (hsr : s < r) (hrt : r < t) (y x : M) :
    Integrable (fun v => d.correctedKernel b q₀ g Q N a z r (t, v, x) *
      d.correctedKernel b q₀ g Q N a z s (r, y, v))
      (riemannianVolumeMeasure (I := I) (M := M) (g r)) ∧
    d.correctedKernel b q₀ g Q N a z s (t, y, x) =
      ∫ v, d.correctedKernel b q₀ g Q N a z r (t, v, x) *
        d.correctedKernel b q₀ g Q N a z s (r, y, v)
          ∂riemannianVolumeMeasure (I := I) (M := M) (g r) := by
  have hsz : s < z := (hsr.trans hrt).trans_le ht.2
  have hrz : r < z := hrt.trans_le ht.2
  have hN' : (((0 : ℕ) + 2 : ℕ) : ℝ) <
      (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by simpa using hN
  let u : ℝ → M → ℝ := fun q v => d.correctedKernel b q₀ g Q N a z s (q, y, v)
  obtain ⟨hK, hcK, _⟩ := d.correctedKernel_chart_classical b q₀ g hJ₀ hJ hg Q hQ hN'
    hKJ hJJ₀ hs hsz y
  have hcl := d.correctedKernel_classical b q₀ g hJ₀ hJ hg Q hQ hN' hKJ hJJ₀ hs hsz y
  have hsub : Icc r z ⊆ Ioc s z := fun q hq => ⟨hsr.trans_le hq.1, hq.2⟩
  have hu : IsPotentialHeatSolution g Q r z (u r) u := by
    refine ⟨?_, ?_, ?_, fun _ => rfl⟩
    · exact (continuousOn_uncurry_of_finiteChartJetFamily d.cores d.cover 2 (Ioc s z)
        u hK hcK).mono (Set.prod_mono hsub Subset.rfl)
    · intro q hq
      exact hK q (hsub ⟨hq.1.le, hq.2.le⟩)
    · intro q hq v
      exact (hcl.2 q (hsub ⟨hq.1.le, hq.2.le⟩) v).hasDerivAt
        (Icc_mem_nhds (hsr.trans hq.1) hq.2)
  have hφ : Continuous (u r) := (hK r ⟨hsr, hr.2⟩).continuous
  have he := d.continuousDataSolution_unique b q₀ g hJ₀ hJ hg Q hQ hN hKJ hJJ₀ hr hrz
    (u r) hφ u hu t ⟨hrt.le, ht.2⟩ x
  have hN₀ : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by linarith
  obtain ⟨hi, hrep⟩ := d.correctedKernel_represents_solution b q₀ g hJ₀ hJ hg Q hQ hN₀
    hKJ hJJ₀ hr ht hrt (u r) hφ x
  exact ⟨hi, he.trans hrep⟩

end HeatParametrix
