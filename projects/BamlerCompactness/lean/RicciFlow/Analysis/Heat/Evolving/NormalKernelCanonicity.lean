/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalKernelPoleContinuity
import RicciFlow.Analysis.Heat.Evolving.NormalKernelRepresentation
import RicciFlow.Analysis.Heat.Evolving.NormalSolutionUniqueness
import RicciFlow.Analysis.IntegralKernel.ContinuousPairing

/-!
# Canonicity and nonnegativity of the original corrected kernel

The actual corrected kernel represents the constructed continuous-data
solution at every positive time gap. The original earlier slice volume and
original Volterra correction are retained throughout the actual integrals.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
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

/-- The original corrected kernel is pointwise nonnegative at positive gaps.
This follows from actual positivity of the solution operator and continuous
pairing separation, with the original earlier Riemannian volume. -/
theorem NormalParametrixAtlas.correctedKernel_nonneg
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
    {s t : ℝ} (hs : s ∈ Icc a z) (ht : t ∈ Icc a z) (hst : s < t) :
    ∀ y x : M, 0 ≤ d.correctedKernel b q₀ g Q N a z s (t, y, x) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) (g s)
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (g s)
  have hN₀ : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by linarith
  intro y x
  have hc : Continuous (fun v => d.correctedKernel b q₀ g Q N a z s (t, v, x)) :=
    (d.correctedKernel_continuous_poles b q₀ g hJ₀ hJ hg Q hQ hN₀ hKJ hJJ₀
    hs ht hst).comp (continuous_id.prodMk (continuous_const (y := x)))
  apply nonneg_of_continuous_nonneg_pairings μ hc _ y
  intro φ hφ hφ₀
  rw [← (d.correctedKernel_represents_solution b q₀ g hJ₀ hJ hg Q hQ hN₀ hKJ hJJ₀
    hs ht hst φ hφ x).2]
  exact d.continuousDataSolution_nonneg b q₀ g hJ₀ hJ hg Q hQ hN hKJ hJJ₀ hs
    (hst.trans_le ht.2) φ hφ hφ₀ t ⟨hst.le, ht.2⟩ x

/-- Any two admissible classical truncation orders, original atlas choices,
orthonormal bases and reference metrics give exactly the same original
kernel on their common closed slab and positive-gap domain. -/
theorem NormalParametrixAtlas.correctedKernel_eq_of_choices
    (b b' : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ q₁ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J)
    (d' : NormalParametrixAtlas b' g Q J₀ J) {N N' : ℕ}
    (hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    (hN' : (2 : ℝ) < (N' : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {s t : ℝ} (hs : s ∈ Icc a z) (ht : t ∈ Icc a z) (hst : s < t) :
    ∀ y x : M, d.correctedKernel b q₀ g Q N a z s (t, y, x) =
      d'.correctedKernel b' q₁ g Q N' a z s (t, y, x) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) (g s)
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (g s)
  have hN₀ : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by linarith
  have hN₀' : (0 : ℝ) < (N' : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by linarith
  intro y x
  have hc : Continuous (fun v => d.correctedKernel b q₀ g Q N a z s (t, v, x)) :=
    (d.correctedKernel_continuous_poles b q₀ g hJ₀ hJ hg Q hQ hN₀ hKJ hJJ₀
    hs ht hst).comp (continuous_id.prodMk (continuous_const (y := x)))
  have hc' : Continuous (fun v => d'.correctedKernel b' q₁ g Q N' a z s (t, v, x)) :=
    (d'.correctedKernel_continuous_poles b' q₁ g hJ₀ hJ hg Q hQ hN₀' hKJ hJJ₀
    hs ht hst).comp (continuous_id.prodMk (continuous_const (y := x)))
  apply congrFun (eq_of_continuous_pairings μ hc hc' ?_) y
  intro φ hφ
  rw [← (d.correctedKernel_represents_solution b q₀ g hJ₀ hJ hg Q hQ hN₀ hKJ hJJ₀
      hs ht hst φ hφ x).2,
    ← (d'.correctedKernel_represents_solution b' q₁ g hJ₀ hJ hg Q hQ hN₀' hKJ hJJ₀
      hs ht hst φ hφ x).2]
  have hu := d.continuousDataSolution_isPotentialHeatSolution b q₀ g hJ₀ hJ hg Q hQ hN
    hKJ hJJ₀ hs (hst.trans_le ht.2) φ hφ
  exact d'.continuousDataSolution_unique b' q₁ g hJ₀ hJ hg Q hQ hN' hKJ hJJ₀ hs
    (hst.trans_le ht.2) φ hφ _ hu t ⟨hst.le, ht.2⟩ x

end HeatParametrix
