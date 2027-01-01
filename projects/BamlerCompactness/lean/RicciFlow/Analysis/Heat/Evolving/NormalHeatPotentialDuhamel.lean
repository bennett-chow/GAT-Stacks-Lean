/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalHeatPotentialGenerator
import RicciFlow.Analysis.Heat.Evolving.NormalHeatPotentialDerivative
import RicciFlow.Analysis.Heat.Evolving.NormalResidualPotential

/-!
# Actual Duhamel differentiation in retained finite chart norms

The genuine time derivative of the original scalar heat potential is the
forcing plus its canonical spatial generator plus the original residual time
potential. Spatial and time integration commute only after their actual
integrability and finite regularity have been proved.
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

private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedSpace ℝ (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance

private instance (a b : ℝ) : IsFiniteMeasure (volume : Measure (Icc a b)) where
  measure_univ_lt_top := by
    rw [MeasureTheory.Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top

/-- The integral of the actual applied time derivatives is exactly the
observed generator of the actual potential plus the observed actual residual
potential. No prescribed derivative field or compatible-jet assumption is used. -/
theorem NormalParametrixAtlas.heatPotential_integral_chartDerivative_eq
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ) (hN : 1 ≤ N) {a z t : ℝ}
    (hKJ : Icc a z ⊆ J) (ht : t ∈ Icc a z) (f : ℝ → M → ℝ)
    (hf : ∀ r ∈ Icc a z, ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) (f r))
    (hc : Continuous (fun r : Icc a z => finiteChartJetObservation d.cores (m + 2)
      (f r.val) (hf r.val r.property))) :
    ∃ hA : ContMDiff I 𝓘(ℝ, ℝ) m
        (laplacianSubPotential (g t) (Q t) (d.heatPotential b g Q N a t f)),
    ∃ hE : ContMDiff I 𝓘(ℝ, ℝ) m (d.residualPotential b g Q N a t f),
      (∫ r in a..t, d.heatPotentialChartDerivative b g Q hJ N m f
        (fun r hr => (hf r hr).of_le (by simp)) t r) =
        finiteChartJetObservation d.cores m _ hA + finiteChartJetObservation d.cores m _ hE := by
  let hfm (r : ℝ) (hr : r ∈ Icc a z) : ContMDiff I 𝓘(ℝ, ℝ) m (f r) :=
    (hf r hr).of_le (by simp)
  have hcm : Continuous (fun r : Icc a z =>
      finiteChartJetObservation d.cores m (f r.val) (hfm r.val r.property)) :=
    (finiteChartJetRestrict d.cores (show m ≤ m + 2 by omega)).continuous.comp hc
  obtain ⟨hG, _, _, hiG, _, hA, hAj⟩ :=
    d.heatPotential_generator_regular_and_jets b g hJ₀ hg Q hQ hJ hJJ₀ N m hKJ ht f hf hc
  let Eres (r : Icc a t) := d.extendedResidualAction b g Q N r.val t (f r.val)
  have hrK (r : Icc a t) : r.val ∈ Icc a z := ⟨r.property.1, r.property.2.trans ht.2⟩
  have hEr (r : Icc a t) : ContMDiff I 𝓘(ℝ, ℝ) m (Eres r) :=
    d.contMDiff_extendedResidualAction b g hJ₀ hg Q hQ hJ hJJ₀ N m (f r.val)
      (hf r.val (hrK r)).continuous (hKJ (hrK r)) (hKJ ht) r.property.2
  have heE (r : Icc a t) : finiteChartJetObservation d.cores m (Eres r) (hEr r) =
      d.residualPotentialChartIntegrand b g hJ₀ hg Q hQ hJ hJJ₀ N m f hfm t r.val := by
    rw [residualPotentialChartIntegrand, dite_eq_left (hrK r)]
    exact d.observation_extendedResidualAction b g hJ₀ hg Q hQ hJ hJJ₀ N m (f r.val)
      (hf r.val (hrK r)).continuous (hKJ (hrK r)) (hKJ ht) r.property.2 (hEr r)
  have hH := d.continuousOn_residualPotentialChartIntegrand b g hJ₀ hg Q hQ hJ hJJ₀
    N m hN hKJ f hfm hcm
  have hEc : Continuous (fun r : Icc a t =>
      finiteChartJetObservation d.cores m (Eres r) (hEr r)) := by
    have hh := hH.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      (fun r : Icc a t => ⟨r.property.1, r.property.2, ht.2⟩)
    exact hh.congr (fun r => (heE r).symm)
  have hiE : Integrable (fun r : Icc a t =>
      finiteChartJetObservation d.cores m (Eres r) (hEr r)) :=
    integrableOn_univ.mp (hEc.continuousOn.integrableOn_compact isCompact_univ)
  obtain ⟨_, _, hE, hEj⟩ := d.residualPotential_regular_and_jets b g hJ₀ hg Q hQ hJ hJJ₀
    N m hN hKJ ht f hfm hcm
  have hEj' : finiteChartJetObservation d.cores m _ hE =
      ∫ r : Icc a t, finiteChartJetObservation d.cores m (Eres r) (hEr r) := by
    rw [hEj]
    simp_rw [heE]
    rw [integral_subtype measurableSet_Icc
      (d.residualPotentialChartIntegrand b g hJ₀ hg Q hQ hJ hJJ₀ N m f hfm t),
      integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ht.1]
  let D := d.heatPotentialChartDerivative b g Q hJ N m f hfm t
  obtain ⟨C, _, hdb⟩ := d.heatPotentialChartIntegrand_derivative_bound b g hJ₀ hg Q hQ
    hJ hJJ₀ N m hKJ
  have hD (r : Icc a t) (hrt : r.val < t) : D r.val =
      finiteChartJetObservation d.cores m _ (hG r) +
        finiteChartJetObservation d.cores m (Eres r) (hEr r) := by
    obtain ⟨hR, hd, _⟩ := hdb f hf r.val (hrK r) t ht hrt
    have he : laplacianSubPotential (g t) (Q t)
        (normalParametrixOperator g d.coefficients d.domain d.radius N r.val t (f r.val)) +
        normalResidualOperator g Q d.coefficients d.domain d.radius N r.val t (f r.val) =
        laplacianSubPotential (g t) (Q t) (d.extendedAction b g Q N r.val t (f r.val)) +
          Eres r := by
      simp only [Eres, extendedAction, extendedResidualAction, ite_eq_right hrt.ne]
    have hj := finiteChartJetObservation_congr d.cores m hR ((hG r).add (hEr r)) he
    dsimp only [D, heatPotentialChartDerivative]
    have hder := HasDerivAt.deriv (𝕜 := ℝ) (F := FiniteChartJetSpace d.cores m) hd
    rw [hder, hj, finiteChartJetObservation_add d.cores m _ _ (hG r) (hEr r)]
  have hne : ∀ᵐ r : Icc a t, r.val ≠ t :=
    (ae_restrict_iff_subtype measurableSet_Icc).mp (ae_restrict_of_ae (volume.ae_ne t))
  refine ⟨hA, hE, ?_⟩
  change (∫ r in a..t, D r) = _
  have hdint : (∫ r in a..t, D r) = ∫ r : Icc a t, D r.val := by
    rw [integral_subtype measurableSet_Icc D, integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le ht.1]
  rw [hdint]
  calc
    _ = ∫ r : Icc a t, (finiteChartJetObservation d.cores m _ (hG r) +
        finiteChartJetObservation d.cores m (Eres r) (hEr r)) := by
      apply integral_congr_ae
      filter_upwards [hne] with r hr
      exact hD r (lt_of_le_of_ne r.property.2 hr)
    _ = (∫ r : Icc a t, finiteChartJetObservation d.cores m _ (hG r)) +
        ∫ r : Icc a t, finiteChartJetObservation d.cores m (Eres r) (hEr r) :=
      integral_add hiG hiE
    _ = _ := by rw [← hAj, ← hEj']

/-- The genuine interior time derivative in the retained Cm norm is the
forcing plus the actual canonical generator plus the original residual potential.
The forcing is only continuous in time with Cm+2 spatial regularity. -/
theorem NormalParametrixAtlas.heatPotential_hasDerivAt_duhamel
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ) (hN : 1 ≤ N) {a z : ℝ}
    (hKJ : Icc a z ⊆ J) (f : ℝ → M → ℝ)
    (hf : ∀ r ∈ Icc a z, ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) (f r))
    (hc : Continuous (fun r : Icc a z => finiteChartJetObservation d.cores (m + 2)
      (f r.val) (hf r.val r.property))) :
    ∃ hV : ∀ t ∈ Icc a z, ContMDiff I 𝓘(ℝ, ℝ) m (d.heatPotential b g Q N a t f),
      ∀ t, ∀ _ht : t ∈ Ioo a z,
      ∃ hR : ContMDiff I 𝓘(ℝ, ℝ) m
        (f t + laplacianSubPotential (g t) (Q t) (d.heatPotential b g Q N a t f) +
          d.residualPotential b g Q N a t f),
        HasDerivAt (finiteChartJetFamily d.cores m (Icc a z)
          (fun t => d.heatPotential b g Q N a t f) hV)
          (finiteChartJetObservation d.cores m _ hR) t := by
  obtain ⟨hV, hd⟩ := d.heatPotential_hasDerivAt_integral_generator b g hJ₀ hg Q hQ
    hJ hJJ₀ N m hKJ f hf hc
  refine ⟨hV, ?_⟩
  intro t ht
  obtain ⟨hA, hE, he⟩ := d.heatPotential_integral_chartDerivative_eq b g hJ₀ hg Q hQ
    hJ hJJ₀ N m hN hKJ (Ioo_subset_Icc_self ht) f hf hc
  have hft : ContMDiff I 𝓘(ℝ, ℝ) m (f t) :=
    (hf t (Ioo_subset_Icc_self ht)).of_le (by simp)
  refine ⟨(hft.add hA).add hE, ?_⟩
  have hh := (hd t ht).2
  rw [he] at hh
  rw [finiteChartJetObservation_add d.cores m _ _ (hft.add hA) hE,
    finiteChartJetObservation_add d.cores m _ _ hft hA, add_assoc]
  exact hh

end HeatParametrix
