/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalCorrectionAction
import RicciFlow.Analysis.Integration.Measure.RiemannianSpacetime

/-!
# Joint correction observations in both original times

The earlier Riemannian measure varies through its actual smooth density.
Every finite spatial observation of the original correction action is
continuous jointly in both closed-slab time parameters.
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

/-- The actual correction applied to continuous data has finite spatial
observations jointly continuous in both original closed-slab time variables.
The varying earlier Riemannian measure is retained exactly. -/
theorem NormalParametrixAtlas.correctionAction_joint_observations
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
    (φ : M → ℝ) (hφ : Continuous φ) :
    ∃ hA : ∀ w : Icc a z × Icc a z, ContMDiff I 𝓘(ℝ, ℝ) m
        (d.correctionAction b q₀ g Q N a z w.2.val w.1.val φ),
      Continuous (fun w : Icc a z × Icc a z => finiteChartJetObservation d.cores m
        (d.correctionAction b q₀ g Q N a z w.2.val w.1.val φ) (hA w)) := by
  let : SecondCountableTopology M := by
    let := I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨hF, hcF⟩ := d.residualResolvent_spatial_observations b q₀ g hJ₀ hJ hg Q hQ
    hN hKJ hJJ₀
  let Z := Icc a z × Icc a z
  let f : Z → M → M → ℝ := fun w y x =>
    (riemannianVolumeDensity q₀ (g w.2.val) y * φ y) *
      normalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z
        (w.1.val, x) (w.2.val, y)
  have hf (w : Z) (y : M) : ContMDiff I 𝓘(ℝ, ℝ) m (f w y) :=
    contMDiff_const.mul (hF (w.1, (w.2, y)))
  have hρ : Continuous (fun w : Z × M => riemannianVolumeDensity q₀ (g w.1.2.val) w.2) :=
    (contMDiffOn_riemannianVolumeDensity_fixed q₀ g hJ₀ hg).continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst.snd).prodMk continuous_snd)
      (fun w => ⟨hJJ₀ (hKJ w.1.2.property), mem_univ _⟩)
  have hc : Continuous (fun w : Z × M => finiteChartJetObservation d.cores m
      (f w.1 w.2) (hf w.1 w.2)) := by
    have hh := (hρ.mul (hφ.comp continuous_snd)).smul
      (hcF.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)))
    exact hh.congr (fun w => (finiteChartJetObservation_const_mul d.cores m
      (riemannianVolumeDensity q₀ (g w.1.2.val) w.2 * φ w.2) _
      (hF (w.1.1, (w.1.2, w.2)))).symm)
  obtain ⟨_, _, hA, hcA, _⟩ := finiteChartJetObservation_parametric_integral d.cores d.cover m
    (riemannianVolumeMeasure (I := I) (M := M) q₀) f hf hc
  have he (w : Z) : (fun x => ∫ y, f w y x ∂riemannianVolumeMeasure (I := I) (M := M) q₀) =
      d.correctionAction b q₀ g Q N a z w.2.val w.1.val φ := by
    funext x
    rw [correctionAction,
      integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q₀ (g w.2.val)]
    apply integral_congr_ae
    filter_upwards with y
    dsimp only [f]
    simp only [smul_eq_mul]
    ring
  have hA' (w : Z) : ContMDiff I 𝓘(ℝ, ℝ) m
      (d.correctionAction b q₀ g Q N a z w.2.val w.1.val φ) :=
    (hA w).congr (fun x => (congrFun (he w) x).symm)
  exact ⟨hA', hcA.congr (fun w =>
    finiteChartJetObservation_congr d.cores m (hA w) (hA' w) (he w))⟩

end HeatParametrix
