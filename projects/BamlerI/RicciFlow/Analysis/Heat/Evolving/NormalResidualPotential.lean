/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalExtendedResidual
import RicciFlow.Analysis.Manifold.ChartJetIntegral
import RicciFlow.Analysis.Integration.TriangularContinuity

/-!
# Actual residual potentials with finite spatial regularity

The potential uses the original pointwise residual integral. Continuity of
actual finite spatial observations of the forcing is sufficient; no time
derivative of the forcing, abstract completion, or prescribed output jet is used.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory Filter ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open RicciFlow.Analysis.Integration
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

/-- The actual time integral of the original scalar residual action. -/
def NormalParametrixAtlas.residualPotential
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (d : NormalParametrixAtlas b g Q J₀ J)
    (N : ℕ) (a t : ℝ) (f : ℝ → M → ℝ) (x : M) : ℝ :=
  ∫ r in a..t, normalResidualOperator g Q d.coefficients d.domain d.radius N r t (f r) x

/-- Observe the actual extended action where the forcing is given; zero outside
the slab only makes the Banach-valued map total. -/
def NormalParametrixAtlas.residualPotentialChartIntegrand
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J)
    (N m : ℕ) {a z : ℝ} (f : ℝ → M → ℝ)
    (hf : ∀ r ∈ Icc a z, ContMDiff I 𝓘(ℝ, ℝ) m (f r))
    (t r : ℝ) : FiniteChartJetSpace d.cores m :=
  if hr : r ∈ Icc a z then d.residualChartJet b g hJ₀ hg Q hQ hJ hJJ₀ N m (f r) (hf r
    hr).continuous (r, t)
  else 0

/-- Continuous forcing in the retained finite norm gives a continuous actual
applied integrand on the closed triangle, including its zero diagonal. -/
theorem NormalParametrixAtlas.continuousOn_residualPotentialChartIntegrand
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
    (hf : ∀ r ∈ Icc a z, ContMDiff I 𝓘(ℝ, ℝ) m (f r))
    (hc : Continuous (fun r : Icc a z => finiteChartJetObservation d.cores m
      (f r.val) (hf r.val r.property))) :
    ContinuousOn (fun p : ℝ × ℝ => d.residualPotentialChartIntegrand b g hJ₀ hg Q hQ hJ hJJ₀ N
      m f hf p.1 p.2)
      {p | a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ z} := by
  let T : Set (ℝ × ℝ) := {p | a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ z}
  let φ (r : Icc a z) := f r.val
  have hφ (r : Icc a z) : ContMDiff I 𝓘(ℝ, ℝ) m (φ r) := hf r.val r.property
  have h := d.continuousOn_residualChartJet_family b g hJ₀ hg Q hQ hJ hJJ₀ N m hN
    isCompact_Icc hKJ univ φ hφ hc.continuousOn
  rw [continuousOn_iff_continuous_domRestrict]
  let k (p : T) : ((ℝ × ℝ) × Icc a z) :=
    ((p.val.2, p.val.1), ⟨p.val.2, p.property.1, p.property.2.1.trans p.property.2.2⟩)
  have hk : Continuous k :=
    ((continuous_subtype_val.snd).prodMk continuous_subtype_val.fst).prodMk
      (continuous_subtype_val.snd.subtype_mk _)
  have hc' := h.comp_continuous hk (fun p =>
    ⟨⟨⟨p.property.1, p.property.2.1.trans p.property.2.2⟩,
      ⟨p.property.1.trans p.property.2.1, p.property.2.2⟩, p.property.2.1⟩, mem_univ _⟩)
  apply hc'.congr
  intro p
  simp only [k, φ, Function.comp_def, Set.domRestrict, residualPotentialChartIntegrand,
    dite_eq_left (show p.val.2 ∈ Icc a z from
      ⟨p.property.1, p.property.2.1.trans p.property.2.2⟩)]

/-- The original scalar residual potential is Cm and its actual jets equal the
integrated actual jets. Both pointwise and Banach integrability are proved. -/
theorem NormalParametrixAtlas.residualPotential_regular_and_jets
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
    (hf : ∀ r ∈ Icc a z, ContMDiff I 𝓘(ℝ, ℝ) m (f r))
    (hc : Continuous (fun r : Icc a z => finiteChartJetObservation d.cores m
      (f r.val) (hf r.val r.property))) :
    (∀ x, IntervalIntegrable (fun r =>
      normalResidualOperator g Q d.coefficients d.domain d.radius N r t (f r) x) volume a t) ∧
      IntervalIntegrable (d.residualPotentialChartIntegrand b g hJ₀ hg Q hQ hJ hJJ₀ N m f hf t)
        volume a t ∧
      ∃ hV : ContMDiff I 𝓘(ℝ, ℝ) m (d.residualPotential b g Q N a t f),
        finiteChartJetObservation d.cores m (d.residualPotential b g Q N a t f) hV =
          ∫ r in a..t, d.residualPotentialChartIntegrand b g hJ₀ hg Q hQ hJ hJJ₀ N m f hf t r := by
  let F (r : Icc a t) := d.extendedResidualAction b g Q N r.val t (f r.val)
  have hrK (r : Icc a t) : r.val ∈ Icc a z := ⟨r.property.1, r.property.2.trans ht.2⟩
  have hF (r : Icc a t) : ContMDiff I 𝓘(ℝ, ℝ) m (F r) :=
    d.contMDiff_extendedResidualAction b g hJ₀ hg Q hQ hJ hJJ₀ N m
      (f r.val) (hf r.val (hrK r)).continuous (hKJ (hrK r)) (hKJ ht) r.property.2
  have he (r : Icc a t) : finiteChartJetObservation d.cores m (F r) (hF r) =
      d.residualPotentialChartIntegrand b g hJ₀ hg Q hQ hJ hJJ₀ N m f hf t r.val := by
    rw [residualPotentialChartIntegrand, dite_eq_left (hrK r)]
    exact d.observation_extendedResidualAction b g hJ₀ hg Q hQ hJ hJJ₀ N m
      (f r.val) (hf r.val (hrK r)).continuous (hKJ (hrK r)) (hKJ ht) r.property.2 (hF r)
  have hH := d.continuousOn_residualPotentialChartIntegrand b g hJ₀ hg Q hQ hJ hJJ₀ N m hN hKJ
    f hf hc
  have hFc : Continuous (fun r => finiteChartJetObservation d.cores m (F r) (hF r)) := by
    have h := hH.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      (fun r : Icc a t => ⟨r.property.1, r.property.2, ht.2⟩)
    exact h.congr (fun r => (he r).symm)
  obtain ⟨hi, hji, hV, hobs⟩ := finiteChartJetObservation_integral d.cores d.cover m volume F hF hFc
  have hval : (fun x => ∫ r : Icc a t, F r x) = d.residualPotential b g Q N a t f := by
    funext x
    rw [integral_subtype measurableSet_Icc
      (fun r => d.extendedResidualAction b g Q N r t (f r) x), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ht.1]
    exact d.intervalIntegral_extendedResidualAction b g Q N a t f x
  have hV' : ContMDiff I 𝓘(ℝ, ℝ) m (d.residualPotential b g Q N a t f) := hval ▸ hV
  refine ⟨?_, ?_, hV', ?_⟩
  · intro x
    have hext : IntervalIntegrable (fun r => d.extendedResidualAction b g Q N r t (f r) x)
      volume a t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
      exact (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mpr (hi x)
    apply hext.congr_ae
    filter_upwards [ae_restrict_of_ae (volume.ae_ne t)] with r hr
    simp only [extendedResidualAction, ite_eq_right hr]
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    apply (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mpr
    exact hji.congr (Filter.Eventually.of_forall he)
  · rw [← finiteChartJetObservation_congr d.cores m hV hV' hval]
    rw [hobs]
    have he' : (fun r : Icc a t => finiteChartJetObservation d.cores m (F r) (hF r)) =
        fun r : Icc a t => d.residualPotentialChartIntegrand b g hJ₀ hg Q hQ hJ hJJ₀ N m f hf t
          r.val := funext he
    rw [he', integral_subtype measurableSet_Icc
      (d.residualPotentialChartIntegrand b g hJ₀ hg Q hQ hJ hJJ₀ N m f hf t),
        integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le ht.1]

/-- The actual potential is continuous in the same finite chart norm through
both endpoints, and its genuine right initial derivative is zero. Only continuity in time is
  used. -/
theorem NormalParametrixAtlas.residualPotential_continuous_and_initial_derivative
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ) (hN : 1 ≤ N) {a z : ℝ}
    (haz : a < z) (hKJ : Icc a z ⊆ J) (f : ℝ → M → ℝ)
    (hf : ∀ r ∈ Icc a z, ContMDiff I 𝓘(ℝ, ℝ) m (f r))
    (hc : Continuous (fun r : Icc a z => finiteChartJetObservation d.cores m
      (f r.val) (hf r.val r.property))) :
    ∃ hV : ∀ t ∈ Icc a z, ContMDiff I 𝓘(ℝ, ℝ) m (d.residualPotential b g Q N a t f),
      ContinuousOn (finiteChartJetFamily d.cores m (Icc a z)
        (fun t => d.residualPotential b g Q N a t f) hV) (Icc a z) ∧
      HasDerivWithinAt (finiteChartJetFamily d.cores m (Icc a z)
        (fun t => d.residualPotential b g Q N a t f) hV)
        0 (Icc a z) a := by
  let : CompleteSpace (FiniteChartJetSpace d.cores m) := finiteChartJetSpace_complete d.cores m
  have hreg (t : ℝ) (ht : t ∈ Icc a z) :=
    (d.residualPotential_regular_and_jets b g hJ₀ hg Q hQ hJ hJJ₀ N m hN hKJ ht f hf hc).2.2
  choose hV hobs using hreg
  let A := d.residualPotentialChartIntegrand b g hJ₀ hg Q hQ hJ hJJ₀ N m f hf
  have hA := d.continuousOn_residualPotentialChartIntegrand b g hJ₀ hg Q hQ hJ hJJ₀ N m hN hKJ
    f hf hc
  have he (t : ℝ) (ht : t ∈ Icc a z) :
      finiteChartJetFamily d.cores m (Icc a z) (fun t => d.residualPotential b g Q N a t f) hV t =
        ∫ r in a..t, A t r := by
    rw [finiteChartJetFamily_eq d.cores m (Icc a z) _ hV ht (hV t ht)]
    exact hobs t ht
  refine ⟨hV, (continuousOn_triangular_integral A hA).congr he, ?_⟩
  have hd := (hasDerivWithinAt_triangular_integral_initial haz A hA).mono
    (show Icc a z ⊆ Ici a from Icc_subset_Ici_self)
  have haa : A a a = 0 := by
    dsimp only [A]
    rw [residualPotentialChartIntegrand,
      dite_eq_left (show a ∈ Icc a z from ⟨le_rfl, haz.le⟩)]
    exact d.residualChartJet_diag b g hJ₀ hg Q hQ hJ hJJ₀ N m
      (f a) (hf a ⟨le_rfl, haz.le⟩).continuous a
  rw [haa] at hd
  exact hd.congr he (he a ⟨le_rfl, haz.le⟩)

end HeatParametrix
