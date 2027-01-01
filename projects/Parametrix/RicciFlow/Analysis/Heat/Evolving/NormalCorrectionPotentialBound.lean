/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalCorrectionActionBound
import RicciFlow.Analysis.Heat.Evolving.NormalHeatPotentialBound

/-! # The original Volterra correction action has a uniform linear time-gap bound -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family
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

/-- The actual Volterra correction to the solution operator is O(t-s) in
Cm for continuous input, uniformly in both endpoint times. One constant is
chosen before the input and its uniform scalar bound. -/
theorem NormalParametrixAtlas.correctionPotential_uniform_gap_bound
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {m N : ℕ}
    (hN : (m : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    : ∃ C ≥ 1, ∀ s ∈ Icc a z, ∀ t ∈ Icc s z,
      ∀ φ : M → ℝ, Continuous φ → ∀ B ≥ 0, (∀ x, |φ x| ≤ B) →
      ∃ hV : ContMDiff I 𝓘(ℝ, ℝ) m (d.heatPotential b g Q N s t
        (fun r => d.correctionAction b q₀ g Q N a z s r φ)),
        ‖finiteChartJetObservation d.cores m (d.heatPotential b g Q N s t
          (fun r => d.correctionAction b q₀ g Q N a z s r φ)) hV‖ ≤ C * (t - s) * B := by
  obtain ⟨A, hA, hbA⟩ := d.correctionAction_uniform_bound b q₀ g hJ₀ hJ hg Q hQ
    hN hKJ hJJ₀
  obtain ⟨C, hC, hbV⟩ := d.heatPotential_uniform_gap_bound b g hJ₀ hJ hg Q hQ
    N m hKJ hJJ₀
  refine ⟨C * A, by nlinarith, ?_⟩
  intro s hs t ht φ hφ B hB hbound
  have hsub : Icc s z ⊆ Icc a z := Icc_subset_Icc hs.1 le_rfl
  obtain ⟨_, hreg, hcont⟩ := d.correctionAction_regular b q₀ g hJ₀ hJ hg Q hQ
    hN hKJ hJJ₀ hs φ hφ
  let f := fun r => d.correctionAction b q₀ g Q N a z s r φ
  let hf (r : ℝ) (hr : r ∈ Icc s z) := hreg r (hsub hr)
  have hc : Continuous (fun r : Icc s z => finiteChartJetObservation d.cores m
      (f r.val) (hf r.val r.property)) :=
    hcont.comp (continuous_subtype_val.subtype_mk (fun r : Icc s z => hsub r.property))
  have hb (r : ℝ) (hr : r ∈ Icc s z) :
      ‖finiteChartJetObservation d.cores m (f r) (hf r hr)‖ ≤ A * B := by
    obtain ⟨_, hn⟩ := hbA s hs r (hsub hr) φ hφ B hB hbound
    exact hn
  obtain ⟨hV, hnV⟩ := hbV s hs f hf hc (A * B) (mul_nonneg (by linarith) hB) hb t ht
  refine ⟨hV, hnV.trans_eq ?_⟩
  ring

end HeatParametrix
