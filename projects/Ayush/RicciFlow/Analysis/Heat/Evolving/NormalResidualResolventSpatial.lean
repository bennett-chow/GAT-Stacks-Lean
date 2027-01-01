/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalResidualResolventContinuity
import RicciFlow.Analysis.Heat.Evolving.NormalResidualSpatialObservation
import RicciFlow.Analysis.Manifold.ChartJetParametricIntegral
import RicciFlow.Analysis.Manifold.ChartJetSub

/-!
# Finite spatial regularity of the actual correction

The genuine left resolvent equation recovers finite spatial regularity of the
already constructed continuous correction. Its forcing slices and actual finite
chart observations depend continuously on both times and the earlier pole.
No differentiability of an infinite series is assumed or asserted here.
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

/-- The original correction has actual finite spatial slices and jointly
continuous observations in both original times and the earlier geometric pole.
The regularity follows from its proved integral equation, not a formal jet series. -/
theorem NormalParametrixAtlas.residualResolvent_spatial_observations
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
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀) :
    ∃ hF : ∀ w : Icc a z × (Icc a z × M), ContMDiff I 𝓘(ℝ, ℝ) m
        (fun x => normalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z
          (w.1.val, x) (w.2.1.val, w.2.2)),
      Continuous (fun w : Icc a z × (Icc a z × M) => finiteChartJetObservation d.cores m
        (fun x => normalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z
          (w.1.val, x) (w.2.1.val, w.2.2)) (hF w)) := by
  let : SecondCountableTopology M := by
    let := I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact H M
  have hN₀ : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 :=
    lt_of_le_of_lt (Nat.cast_nonneg m) hN
  let Y := Icc a z × M
  let Z := Icc a z × Y
  let μ := riemannianVolumeMeasure (I := I) (M := M) q₀
  let ρ := riemannianSpacetimeDensity q₀ g a z
  let ν := timeSlabMeasure μ a z ρ a z
  let ι := timeSlabEmbedding (M := M) a z
  let R := normalResidualKernel g Q d.coefficients d.domain d.radius N
  let F := normalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z
  obtain ⟨V, _, hmass⟩ := exists_riemannianSpacetimeDensity_mass_bound q₀ g hJ₀ hg
    (hKJ.trans hJJ₀)
  let : IsFiniteMeasure ν := timeSlabMeasure_isFiniteMeasure μ a z V ρ
    (measurable_riemannianSpacetimeDensity q₀ g hJ₀ hg (hKJ.trans hJJ₀)) hmass a z
  obtain ⟨hR, hcR⟩ := d.residualKernel_spatial_observations_on_slab b g hJ₀ hJ hg Q hQ hN hKJ
  have hι : Continuous ι := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hcF : Continuous (fun w : Y × Y => F (ι w.1) (ι w.2)) :=
    (d.continuousOn_residualResolvent b q₀ g hJ₀ hJ hg Q hQ hN₀ hKJ hJJ₀).comp_continuous
      ((hι.comp continuous_fst).prodMk (hι.comp continuous_snd))
      (fun w => ⟨⟨w.1.1.property, mem_univ _⟩, ⟨w.2.1.property, mem_univ _⟩⟩)
  let f : Z → Y → M → ℝ := fun w r x => F (ι r) (ι w.2) * R (w.1.val, x) (ι r)
  have hf : ∀ w r, ContMDiff I 𝓘(ℝ, ℝ) m (f w r) :=
    fun w r => contMDiff_const.mul (hR w.1.val w.1.property (ι r))
  have ho (w : Z) (r : Y) : finiteChartJetObservation d.cores m (f w r) (hf w r) =
      F (ι r) (ι w.2) • finiteChartJetObservation d.cores m
        (fun x => R (w.1.val, x) (ι r)) (hR w.1.val w.1.property (ι r)) :=
    finiteChartJetObservation_const_mul d.cores m (F (ι r) (ι w.2)) _ _
  have hc : Continuous (fun w : Z × Y => finiteChartJetObservation d.cores m
      (f w.1 w.2) (hf w.1 w.2)) := by
    have hh := (hcF.comp (continuous_snd.prodMk continuous_fst.snd)).smul
      (hcR.comp (continuous_fst.fst.prodMk continuous_snd))
    exact hh.congr (fun w => (ho w.1 w.2).symm)
  obtain ⟨_, _, hV, hcV, _⟩ :=
    finiteChartJetObservation_parametric_integral d.cores d.cover m ν f hf hc
  have he (w : Z) : (fun x => F (w.1.val, x) (ι w.2)) =
      (fun x => (-1 : ℝ) * (R (w.1.val, x) (ι w.2) + ∫ r, f w r x ∂ν)) := by
    funext x
    have h := (d.residualResolvent_identity b q₀ g hJ₀ hJ hg Q hQ hN₀ hKJ hJJ₀
      (w.1.val, x) (ι w.2) w.1.property w.2.1.property).2
    have hi : (∫ r, f w r x ∂ν) =
        ∫ r, R (w.1.val, x) r * F r (ι w.2) ∂riemannianSpacetimeMeasure q₀ g a z := by
      calc
        _ = ∫ r : Y, R (w.1.val, x) (ι r) * F (ι r) (ι w.2) ∂ν := by
          apply integral_congr_ae
          exact Eventually.of_forall (fun r => mul_comm _ _)
        _ = _ := integral_timeSlabMeasure μ a z ρ a z Subset.rfl
          (F := ℝ) (fun r => R (w.1.val, x) r * F r (ι w.2))
    rw [hi]
    change R (w.1.val, x) (ι w.2) + F (w.1.val, x) (ι w.2) +
      (∫ r, R (w.1.val, x) r * F r (ι w.2) ∂riemannianSpacetimeMeasure q₀ g a z) = 0 at h
    linarith
  have hG (w : Z) : ContMDiff I 𝓘(ℝ, ℝ) m (fun x => F (w.1.val, x) (ι w.2)) := by
    rw [he w]
    exact contMDiff_const.mul ((hR w.1.val w.1.property (ι w.2)).add (hV w))
  refine ⟨hG, ?_⟩
  have hobs (w : Z) : finiteChartJetObservation d.cores m
      (fun x => F (w.1.val, x) (ι w.2)) (hG w) =
      (-1 : ℝ) • (finiteChartJetObservation d.cores m
        (fun x => R (w.1.val, x) (ι w.2)) (hR w.1.val w.1.property (ι w.2)) +
        finiteChartJetObservation d.cores m (fun x => ∫ r, f w r x ∂ν) (hV w)) := by
    rw [finiteChartJetObservation_congr d.cores m (hG w)
      (contMDiff_const.mul ((hR w.1.val w.1.property (ι w.2)).add (hV w))) (he w)]
    change finiteChartJetObservation d.cores m
      (fun x => (-1 : ℝ) * ((fun y => R (w.1.val, y) (ι w.2)) +
        (fun y => ∫ r, f w r y ∂ν)) x) _ = _
    rw [finiteChartJetObservation_const_mul d.cores m (-1)
      ((fun y => R (w.1.val, y) (ι w.2)) + (fun y => ∫ r, f w r y ∂ν))
      ((hR w.1.val w.1.property (ι w.2)).add (hV w))]
    rw [finiteChartJetObservation_add d.cores m _ _
      (hR w.1.val w.1.property (ι w.2)) (hV w)]
  exact ((continuous_const (y := (-1 : ℝ))).smul (hcR.add hcV)).congr (fun w => (hobs w).symm)

end HeatParametrix
