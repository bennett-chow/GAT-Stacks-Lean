/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalResidualResolventSpatial
import RicciFlow.Analysis.Heat.Evolving.NormalCorrectedKernel
import RicciFlow.Analysis.Manifold.ChartJetUniformConvergence
import RicciFlow.Analysis.Heat.Evolving.NormalHeatPotentialBound

/-! # Uniform bounds for the actual potential-kernel correction -/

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

/-- The same actual signed resolvent convolution has a uniform Cm gap
bound before both endpoint times and both spatial poles are selected. -/
theorem NormalParametrixAtlas.resolventPotential_uniform_gap_bound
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
    : ∃ C ≥ 1, ∀ s ∈ Icc a z, ∀ t ∈ Icc s z, ∀ y : M,
      ∃ hV : ContMDiff I 𝓘(ℝ, ℝ) m (d.heatPotential b g Q N s t
        (fun r x => normalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z
          (r, x) (s, y))),
        ‖finiteChartJetObservation d.cores m (d.heatPotential b g Q N s t
          (fun r x => normalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z
            (r, x) (s, y))) hV‖ ≤ C * (t - s) := by
  obtain ⟨hF, hcF⟩ := d.residualResolvent_spatial_observations b q₀ g hJ₀ hJ hg Q hQ
    hN hKJ hJJ₀
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn hcF.continuousOn
  let B := max 1 R
  have hB : 1 ≤ B := le_max_left _ _
  obtain ⟨C, hC, hb⟩ := d.heatPotential_uniform_gap_bound b g hJ₀ hJ hg Q hQ
    N m hKJ hJJ₀
  refine ⟨C * B, by nlinarith, ?_⟩
  intro s hs t ht y
  have hsub : Icc s z ⊆ Icc a z := Icc_subset_Icc hs.1 le_rfl
  let f := fun r x => normalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z
    (r, x) (s, y)
  let hf (r : ℝ) (hr : r ∈ Icc s z) := hF (⟨r, hsub hr⟩, (⟨s, hs⟩, y))
  have hc : Continuous (fun r : Icc s z => finiteChartJetObservation d.cores m
      (f r.val) (hf r.val r.property)) :=
    hcF.comp ((continuous_subtype_val.subtype_mk (fun r : Icc s z => hsub r.property)).prodMk
      (continuous_const (y := ((⟨s, hs⟩ : Icc a z), y))))
  have hbound (r : ℝ) (hr : r ∈ Icc s z) :
      ‖finiteChartJetObservation d.cores m (f r) (hf r hr)‖ ≤ B :=
    (hR (⟨r, hsub hr⟩, (⟨s, hs⟩, y)) (mem_univ _)).trans (le_max_right _ _)
  obtain ⟨hV, hn⟩ := hb s hs f hf hc B (by linarith) hbound t ht
  refine ⟨hV, hn.trans_eq ?_⟩
  ring

/-- For a sufficiently high actual truncation, its corrected kernel differs
pointwise from its actual finite parametrix by O(t-s), uniformly on the closed
slab and over both poles, for a general scalar potential. -/
theorem NormalParametrixAtlas.correctedKernel_uniform_gap_remainder
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {N : ℕ}
    (hN : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    : ∃ C ≥ 1, ∀ s ∈ Icc a z, ∀ t ∈ Icc s z, ∀ x y : M,
      |d.correctedKernel b q₀ g Q N a z s (t, y, x) -
        normalParametrix g d.coefficients d.domain d.radius N s (t, y, x)| ≤ C * (t - s) := by
  obtain ⟨C, hC, hb⟩ := d.resolventPotential_uniform_gap_bound b q₀ g hJ₀ hJ hg Q hQ
    (m := 0) (by simpa only [Nat.cast_zero] using hN) hKJ hJJ₀
  refine ⟨C, hC, fun s hs t ht x y => ?_⟩
  obtain ⟨hV, hn⟩ := hb s hs t ht y
  simp only [correctedKernel, add_sub_cancel_left]
  have h := norm_apply_le_finiteChartJetObservation d.cores d.cover 0 _ hV x
  rw [Real.norm_eq_abs] at h
  exact h.trans hn

end HeatParametrix
