/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalKernelCanonicity

/-!
# All-order actual spatial regularity from canonicity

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

/-- One fixed original classical corrected kernel has all orders of
actual spatial differentiability in its later pole. The truncation order is
increased only in the proof and equality is supplied by genuine canonicity. -/
theorem NormalParametrixAtlas.correctedKernel_contMDiff_space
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
    {s t : ℝ} (hs : s ∈ Icc a z) (ht : t ∈ Icc a z) (hst : s < t) (y : M) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => d.correctedKernel b q₀ g Q N a z s (t, y, x)) := by
  rw [contMDiff_infty]
  intro m
  let N' := m + Module.finrank ℝ E + 4
  have hN' : ((m + 2 : ℕ) : ℝ) < (N' : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by
    simp only [N', Nat.cast_add, Nat.cast_ofNat]
    have hn := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)
    linarith
  have hN₂' : (2 : ℝ) < (N' : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by
    have hm := Nat.cast_nonneg (α := ℝ) m
    push_cast at hN'
    linarith
  have hreg := (d.correctedKernel_classical b q₀ g hJ₀ hJ hg Q hQ hN' hKJ hJJ₀ hs
    (hst.trans_le ht.2) y).1 t ⟨hst, ht.2⟩
  have hm : (m : WithTop ℕ∞) ≤ (m + 2 : ℕ) := by exact_mod_cast Nat.le_add_right m 2
  apply (hreg.of_le hm).congr
  intro x
  exact d.correctedKernel_eq_of_choices b b q₀ q₀ g hJ₀ hJ hg Q hQ d hN hN₂' hKJ hJJ₀
    hs ht hst y x

/-- For one fixed original construction, every positive-time solution
slice from continuous data is genuinely spatially smooth. No input derivatives
are introduced when a higher auxiliary truncation is used in the proof. -/
theorem NormalParametrixAtlas.continuousDataSolution_contMDiff_space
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
    {s t : ℝ} (hs : s ∈ Icc a z) (ht : t ∈ Icc a z) (hst : s < t) (φ : M → ℝ) (hφ : Continuous φ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (d.continuousDataSolution b q₀ g Q N a z s t φ) := by
  rw [contMDiff_infty]
  intro m
  let N' := m + Module.finrank ℝ E + 4
  have hN' : ((m + 2 : ℕ) : ℝ) < (N' : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by
    simp only [N', Nat.cast_add, Nat.cast_ofNat]
    have hn := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)
    linarith
  have hN₂' : (2 : ℝ) < (N' : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by
    have hm := Nat.cast_nonneg (α := ℝ) m
    push_cast at hN'
    linarith
  have hreg := (d.continuousDataSolution_classical b q₀ g hJ₀ hJ hg Q hQ hN' hKJ hJJ₀ hs
    (hst.trans_le ht.2) φ hφ).1 t ⟨hst, ht.2⟩
  have hu := d.continuousDataSolution_isPotentialHeatSolution b q₀ g hJ₀ hJ hg Q hQ hN
    hKJ hJJ₀ hs (hst.trans_le ht.2) φ hφ
  have hm : (m : WithTop ℕ∞) ≤ (m + 2 : ℕ) := by exact_mod_cast Nat.le_add_right m 2
  apply (hreg.of_le hm).congr
  intro x
  exact d.continuousDataSolution_unique b q₀ g hJ₀ hJ hg Q hQ hN₂' hKJ hJJ₀ hs
    (hst.trans_le ht.2) φ hφ _ hu t ⟨hst.le, ht.2⟩ x

end HeatParametrix
