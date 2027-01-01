/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalCorrectionAction
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityContinuity

/-!
# Joint initial-time and terminal-time continuity of the parametrix correction

The earlier Riemannian volume is allowed to move. Rewriting it against one fixed
volume preserves the actual correction and supplies jointly continuous spatial
jet observations, including the time diagonal.
-/

noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry ChartedSpace
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature
open scoped ContDiff Topology Manifold

namespace HeatParametrix

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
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

/-- The correction acting on fixed continuous data has continuous actual spatial
jet observations in both times, with its original moving earlier volume. -/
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
  have hρ := riemannianVolumeDensity_family_continuousOn q₀ g
    (fun α i j => (chartGramMatrix_joint_contMDiffOn g J₀ hg α i j).continuousOn)
  have hρc : Continuous (fun w : Icc a z × M =>
      riemannianVolumeDensity q₀ (g w.1.val) w.2) :=
    hρ.comp_continuous (continuous_subtype_val.prodMap continuous_id)
      (fun w => ⟨hJJ₀ (hKJ w.1.property), mem_univ _⟩)
  let P := Icc a z × Icc a z
  let c (w : P) (y : M) := riemannianVolumeDensity q₀ (g w.2.val) y * φ y
  let f (w : P) (y x : M) := c w y *
    normalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z
      (w.1.val, x) (w.2.val, y)
  have hf : ∀ w y, ContMDiff I 𝓘(ℝ, ℝ) m (f w y) :=
    fun w y => contMDiff_const.mul (hF (w.1, (w.2, y)))
  have hc : Continuous (fun w : P × M =>
      finiteChartJetObservation d.cores m (f w.1 w.2) (hf w.1 w.2)) := by
    have hscalar : Continuous (fun w : P × M => c w.1 w.2) :=
      (hρc.comp (continuous_fst.snd.prodMk continuous_snd)).mul
      (hφ.comp continuous_snd)
    have h := hscalar.smul
      (hcF.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)))
    exact h.congr (fun w =>
      (finiteChartJetObservation_const_mul d.cores m (c w.1 w.2) _
        (hF (w.1.1, (w.1.2, w.2)))).symm)
  obtain ⟨_, _, hA, hcA, _⟩ := finiteChartJetObservation_parametric_integral d.cores d.cover m
    (riemannianVolumeMeasure I M q₀) f hf hc
  have he (w : P) : d.correctionAction b q₀ g Q N a z w.2.val w.1.val φ =
      fun x => ∫ y, f w y x ∂riemannianVolumeMeasure I M q₀ := by
    funext x
    rw [correctionAction, integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q₀]
    apply integral_congr_ae
    filter_upwards [] with y
    simp only [f, c, smul_eq_mul, mul_assoc]
  have hA' (w : P) : ContMDiff I 𝓘(ℝ, ℝ) m
      (d.correctionAction b q₀ g Q N a z w.2.val w.1.val φ) := he w ▸ hA w
  exact ⟨hA', hcA.congr (fun w =>
    finiteChartJetObservation_congr d.cores m (hA w) (hA' w) (he w).symm)⟩

end HeatParametrix
