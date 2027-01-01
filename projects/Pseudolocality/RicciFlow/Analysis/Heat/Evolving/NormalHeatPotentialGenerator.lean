/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalHeatPotential
import RicciFlow.Geometry.Operator.GeneratorJetIntegral

/-!
# The actual spatial generator of a heat potential

Forcing continuous in Cm+2 gives actual integrable Cm generator observations.
They integrate to the generator of the original scalar heat potential.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory Filter ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open RicciFlow.Analysis.Integration RicciFlow.Geometry.Operator
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedAddCommGroup (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance

private instance (a b : ℝ) : IsFiniteMeasure (volume : Measure (Icc a b)) where
  measure_univ_lt_top := by
    rw [MeasureTheory.Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top

/-- The genuine extended action slices have continuous finite observations in
the earlier time, including the identity endpoint. -/
theorem NormalParametrixAtlas.heatPotential_extended_slices_continuous
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ) {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ) {a z t : ℝ}
    (hKJ : Icc a z ⊆ J) (ht : t ∈ Icc a z) (f : ℝ → M → ℝ)
    (hf : ∀ r ∈ Icc a z, ContMDiff I 𝓘(ℝ, ℝ) m (f r))
    (hc : Continuous (fun r : Icc a z => finiteChartJetObservation d.cores m
      (f r.val) (hf r.val r.property)))
    (hU : ∀ r : Icc a t, ContMDiff I 𝓘(ℝ, ℝ) m
      (d.extendedAction b g Q N r.val t (f r.val))) :
    Continuous (fun r : Icc a t => finiteChartJetObservation d.cores m
      (d.extendedAction b g Q N r.val t (f r.val)) (hU r)) := by
  have hH := d.continuousOn_heatPotentialChartIntegrand b g hJ₀ hg Q hJ hJJ₀ N m hKJ f hf hc
  have h := hH.comp_continuous (continuous_const.prodMk continuous_subtype_val)
    (fun r : Icc a t => ⟨r.property.1, r.property.2, ht.2⟩)
  apply h.congr
  intro r
  have hrK : r.val ∈ Icc a z := ⟨r.property.1, r.property.2.trans ht.2⟩
  change d.heatPotentialChartIntegrand b g Q hJ N m f hf t r.val = _
  rw [heatPotentialChartIntegrand, dite_eq_left hrK]
  exact (d.observation_extendedAction b g Q hJ N m (f r.val) (hf r.val hrK)
    (hKJ ht) r.property.2 (hU r)).symm

/-- Actual finite generator jets commute with the original heat-potential
integral. The intermediate scalar slices, their generator and both kinds of
integrability are derived from the continuously observed finite forcing. -/
theorem NormalParametrixAtlas.heatPotential_generator_regular_and_jets
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ) {a z t : ℝ}
    (hKJ : Icc a z ⊆ J) (ht : t ∈ Icc a z) (f : ℝ → M → ℝ)
    (hf : ∀ r ∈ Icc a z, ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) (f r))
    (hc : Continuous (fun r : Icc a z => finiteChartJetObservation d.cores (m + 2)
      (f r.val) (hf r.val r.property))) :
    ∃ hG : ∀ r : Icc a t, ContMDiff I 𝓘(ℝ, ℝ) m
        (laplacianSubPotential (g t) (Q t) (d.extendedAction b g Q N r.val t (f r.val))),
      Continuous (fun r : Icc a t => finiteChartJetObservation d.cores m _ (hG r)) ∧
      (∀ x, Integrable (fun r : Icc a t =>
        laplacianSubPotential (g t) (Q t) (d.extendedAction b g Q N r.val t (f r.val)) x)) ∧
      Integrable (fun r : Icc a t => finiteChartJetObservation d.cores m _ (hG r)) ∧
      ∃ _hV : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) (d.heatPotential b g Q N a t f),
      ∃ hA : ContMDiff I 𝓘(ℝ, ℝ) m
        (laplacianSubPotential (g t) (Q t) (d.heatPotential b g Q N a t f)),
        finiteChartJetObservation d.cores m _ hA =
          ∫ r : Icc a t, finiteChartJetObservation d.cores m _ (hG r) := by
  let U (r : Icc a t) := d.extendedAction b g Q N r.val t (f r.val)
  have hrK (r : Icc a t) : r.val ∈ Icc a z := ⟨r.property.1, r.property.2.trans ht.2⟩
  have hU (r : Icc a t) : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) (U r) :=
    d.contMDiff_extendedAction b g Q hJ N (m + 2) (f r.val) (hf r.val (hrK r))
      (hKJ ht) r.property.2
  have hUc := d.heatPotential_extended_slices_continuous b g hJ₀ hg Q hJ hJJ₀ N (m + 2)
    hKJ ht f hf hc hU
  have hQt : ContMDiff I 𝓘(ℝ, ℝ) ∞ (Q t) := by
    rw [← contMDiffOn_univ]
    exact hQ.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun _ _ => ⟨hJJ₀ (hKJ ht), mem_univ _⟩)
  let hG (r : Icc a t) := contMDiff_laplacianSubPotential (g t) m
    (hQt.of_le (by simp)) (hU r)
  obtain ⟨hi, hji, hV, hobs⟩ := scalarGenerator_integral_and_jets d.cores d.cover
    (g t) (Q t) hQt m volume U hU hUc
  have hval : (fun x => ∫ r : Icc a t, U r x) = d.heatPotential b g Q N a t f := by
    funext x
    rw [integral_subtype measurableSet_Icc
      (fun r => d.extendedAction b g Q N r t (f r) x), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ht.1]
    exact d.intervalIntegral_extendedAction b g Q N a t f x
  have hV' : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) (d.heatPotential b g Q N a t f) := hval ▸ hV
  have hA := contMDiff_laplacianSubPotential (g t) m (hQt.of_le (by simp)) hV'
  refine ⟨hG, continuous_scalarGenerator_observation (g t) (Q t) hQt d.cores m U hU hUc,
    hi, hji, hV', hA, ?_⟩
  rw [← finiteChartJetObservation_congr d.cores m
    (contMDiff_laplacianSubPotential (g t) m (hQt.of_le (by simp)) hV) hA
    (congrArg (laplacianSubPotential (g t) (Q t)) hval)]
  exact hobs

end HeatParametrix
