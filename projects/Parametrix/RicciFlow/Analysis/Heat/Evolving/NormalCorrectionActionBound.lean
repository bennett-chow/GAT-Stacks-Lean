/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalCorrectionAction
import RicciFlow.Geometry.Metric.Family.UniformVolumeDomination

/-! # Uniform finite-jet bounds for the actual correction action -/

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

/-- One constant bounds every actual correction action in the retained Cm
observation norm by any genuine uniform bound for the continuous input. It is
uniform over both closed-slab times and is chosen before the input function. -/
theorem NormalParametrixAtlas.correctionAction_uniform_bound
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
    : ∃ C ≥ 1, ∀ s ∈ Icc a z, ∀ t ∈ Icc a z,
      ∀ φ : M → ℝ, Continuous φ → ∀ B ≥ 0, (∀ x, |φ x| ≤ B) →
      ∃ hA : ContMDiff I 𝓘(ℝ, ℝ) m (d.correctionAction b q₀ g Q N a z s t φ),
        ‖finiteChartJetObservation d.cores m (d.correctionAction b q₀ g Q N a z s t φ) hA‖
          ≤ C * B := by
  let : SecondCountableTopology M := by
    let := I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨hF, hcF⟩ := d.residualResolvent_spatial_observations b q₀ g hJ₀ hJ hg Q hQ
    hN hKJ hJJ₀
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn hcF.continuousOn
  let R₀ := max R 0
  have hR₀ : 0 ≤ R₀ := le_max_right _ _
  have hlocal : LocallySmoothOn g (Icc a z) := by
    intro p hp
    exact ⟨J₀ ×ˢ univ, (hJ₀.prod isOpen_univ).mem_nhds ⟨hJJ₀ (hKJ hp.1), hp.2⟩,
      fun q => (g q.1).inner q.2, hg, fun _ _ _ => rfl⟩
  obtain ⟨V, _hV, hvol⟩ := hlocal.exists_total_volume_bound isCompact_Icc
  refine ⟨max 1 (R₀ * V), le_max_left _ _, ?_⟩
  intro s hs t ht φ hφ B hB hbound
  let f : M → M → ℝ := fun y x => φ y * normalResidualResolvent q₀ g Q
    d.coefficients d.domain d.radius N a z (t, x) (s, y)
  let hf (y : M) : ContMDiff I 𝓘(ℝ, ℝ) m (f y) :=
    contMDiff_const.mul (hF (⟨t, ht⟩, (⟨s, hs⟩, y)))
  have hc : Continuous (fun y => finiteChartJetObservation d.cores m (f y) (hf y)) := by
    have h := hφ.smul (hcF.comp ((continuous_const (y := (⟨t, ht⟩ : Icc a z))).prodMk
      ((continuous_const (y := (⟨s, hs⟩ : Icc a z))).prodMk continuous_id)))
    apply h.congr
    intro y
    exact (finiteChartJetObservation_const_mul d.cores m (φ y) _
      (hF (⟨t, ht⟩, (⟨s, hs⟩, y)))).symm
  obtain ⟨_, _, hA, heA⟩ := finiteChartJetObservation_integral d.cores d.cover m
    (riemannianVolumeMeasure (I := I) (M := M) (g s)) f hf hc
  refine ⟨hA, ?_⟩
  change ‖finiteChartJetObservation d.cores m
    (fun x => ∫ y, f y x ∂riemannianVolumeMeasure (I := I) (M := M) (g s)) hA‖ ≤ _
  rw [heA]
  have hb : ∀ y, ‖finiteChartJetObservation d.cores m (f y) (hf y)‖ ≤ B * R₀ := by
    intro y
    rw [finiteChartJetObservation_const_mul d.cores m (φ y) _
      (hF (⟨t, ht⟩, (⟨s, hs⟩, y))), norm_smul, Real.norm_eq_abs]
    apply mul_le_mul (hbound y) _ (norm_nonneg _) hB
    exact (hR (⟨t, ht⟩, (⟨s, hs⟩, y)) (mem_univ _)).trans (le_max_left _ _)
  calc
    _ ≤ (B * R₀) * (riemannianVolumeMeasure (I := I) (M := M) (g s) univ).toReal :=
      norm_integral_le_of_norm_le_const (Eventually.of_forall hb)
    _ ≤ (B * R₀) * V := mul_le_mul_of_nonneg_left (hvol s hs) (mul_nonneg hB hR₀)
    _ = (R₀ * V) * B := by ring
    _ ≤ max 1 (R₀ * V) * B := mul_le_mul_of_nonneg_right (le_max_right _ _) hB

end HeatParametrix
