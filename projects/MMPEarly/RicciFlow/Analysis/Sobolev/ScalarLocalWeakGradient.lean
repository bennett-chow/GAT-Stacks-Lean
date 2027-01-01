/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
No license is granted by this file.
Authors: Yuan Liao (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Elliptic.MetricExtension
import RicciFlow.Analysis.Sobolev.CompactChartPartition
import RicciFlow.Geometry.Coordinates.CountableCover
import RicciFlow.Analysis.Sobolev.LocalChartTransport
import DifferentialGeometry.Analysis.Calculus.ContDiff.Support

/-!
# Local coordinate weak derivatives and the intrinsic scalar weak gradient

The local coordinate weak laws determine the intrinsic weak gradient for the
original metric and physical volume.
A raw vector field takes values in the model type of its tangent fibers.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The covariant coordinate components of this same field are actual
unweighted Euclidean weak partials on every precompact coordinate domain. -/
def ScalarLocalWeakGradientInput (g : SmoothRiemannianMetric I M)
    (u : M → ℝ) (G : M → E) : Prop :=
  ∀ (α : M) (O : Set Eucl), IsOpen O → IsCompact (closure O) →
    closure O ⊆ Chart.chartTargetEuclid (I := I) α →
    ∀ i : Fin (Module.finrank ℝ E),
      let P := Chart.chartPushedRaw I α (fun x =>
        g.inner x (G x) (chartBasisVecFiber (I := I) α i x))
      MemLp P 2 (volume.restrict O) ∧
        DeGiorgi.HasWeakPartialDeriv i P (Chart.chartPushedRaw I α u) O

/-- The original field realizes the native weak predicate, including pairing
measurability for all smooth sections. Both compact-test terms are integrable. -/
def ScalarLocalWeakGradientOutput (g : SmoothRiemannianMetric I M)
    (u : M → ℝ) (G : M → E) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  HasWeakRiemannianGradLp g u G ∧
    (∀ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      HasCompactSupport (fun x : M => (X x : E)) →
        Integrable (fun x => g.inner x (G x) (X x)) μ ∧
        Integrable (fun x => u x * divergenceG (I := I) g X x) μ) ∧
    MemW1pIntrinsicLp (I := I) (M := M) g 2 u

/-- The local-to-intrinsic weak gradient theorem for a boundaryless manifold. -/
def ScalarLocalWeakGradientFullProp [_boundaryless : I.Boundaryless] : Prop :=
  ∀ (g : SmoothRiemannianMetric I M) (u : M → ℝ) (G : M → E),
    MemLp u 2 (riemannianVolumeMeasure I M g) →
    MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g) →
    ScalarLocalWeakGradientInput g u G →
    ScalarLocalWeakGradientOutput g u G


open DifferentialGeometry.Analysis.Laplacian.MetricExtension hiding chartTargetEuclid
open DifferentialGeometry.Geometry.Coordinates

local notation "Idx" => Fin (Module.finrank ℝ E)

private theorem localChartVolume
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    let e := toEuclidean (E := E)
    let κ := fun y : Eucl => (extChartAt I α).symm (e.symm y)
    let W := (chartAt H α).source ∩ (fun x => e (extChartAt I α x)) ⁻¹' O
    let μW := (riemannianVolumeMeasure I M g).restrict W
    let νO : Measure Eucl := volume.restrict O
    let ρ := densityOnEuclid g α
    IsOpen W ∧ AEMeasurable ρ νO ∧
      (∀ y ∈ O, 0 < ρ y ∧ κ y ∈ W ∧ e (extChartAt I α (κ y)) = y) ∧
      AEMeasurable κ νO ∧ μW = Measure.map κ (νO.withDensity (fun y => ENNReal.ofReal (ρ y))) := by
  dsimp only
  let e := toEuclidean (E := E)
  let κ := fun y : Eucl => (extChartAt I α).symm (e.symm y)
  let A : Set E := e ⁻¹' O
  let W := (chartAt H α).source ∩ (extChartAt I α) ⁻¹' A
  let K := (extChartAt I α).symm '' (e.symm '' closure O)
  have hB : ∀ y ∈ closure O, e.symm y ∈ (extChartAt I α).target := by
    intro y hy
    have h := hOs hy
    rwa [Chart.chartTargetEuclid_eq_preimage_symm (I := I) α] at h
  have hAs : A ⊆ (extChartAt I α).target := by
    intro y hy
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hB (e y) (subset_closure hy)
  have hKs : e.symm '' closure O ⊆ (extChartAt I α).target := by
    rintro _ ⟨y, hy, rfl⟩
    exact hB y hy
  have hK : IsCompact K := (hOc.image e.symm.continuous).image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := I) α).mono hKs)
  have hKsource : K ⊆ (chartAt H α).source := by
    rintro x ⟨y, hy, rfl⟩
    simpa only [extChartAt_source_eq_chartAt_source] using (extChartAt I α).map_target (hKs hy)
  have hW : IsOpen W := by
    have hc : ContinuousOn (extChartAt I α) (chartAt H α).source := by
      simpa only [extChartAt_source_eq_chartAt_source] using continuousOn_extChartAt (I := I) α
    exact hc.isOpen_inter_preimage (chartAt H α).open_source (hO.preimage e.continuous)
  have hWK : W ⊆ K := by
    rintro x ⟨hx, hxo⟩
    refine ⟨extChartAt I α x, ⟨e (extChartAt I α x), subset_closure hxo, e.symm_apply_apply _⟩, ?_⟩
    exact (extChartAt I α).left_inv
      (by simpa only [extChartAt_source_eq_chartAt_source] using hx)
  have hρ : AEMeasurable (densityOnEuclid g α) (volume.restrict O) :=
    ((chartDensityOnE_contDiffOn g α).continuousOn.comp e.symm.continuous.continuousOn
      (fun y hy => hB y (subset_closure hy))).aemeasurable hO.measurableSet
  have hκ : AEMeasurable κ (volume.restrict O) :=
    ((continuousOn_extChartAt_symm (I := I) α).comp e.symm.continuous.continuousOn
      (fun y hy => hB y (subset_closure hy))).aemeasurable hO.measurableSet
  refine ⟨hW, hρ, ?_, hκ, ?_⟩
  · intro y hy
    have hy' := hB y (subset_closure hy)
    have hinv := (extChartAt I α).right_inv hy'
    have heq : e (extChartAt I α (κ y)) = y := (congrArg e hinv).trans (e.apply_symm_apply y)
    refine ⟨Chart.chartDensity_pos_on_target g α hy', ⟨?_, ?_⟩, heq⟩
    · simpa only [extChartAt_source_eq_chartAt_source] using (extChartAt I α).map_target hy'
    · change e (extChartAt I α (κ y)) ∈ O
      rwa [heq]
  have hvol : (riemannianVolumeMeasure I M g).restrict W =
      (chartLocalMeasure g α).restrict W := by
    rw [← Measure.restrict_restrict_of_subset hWK,
      riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict g α hK hKsource,
      Measure.restrict_restrict_of_subset hWK]
  let μE : Measure E := (modelHaar (E := E)).restrict A
  let Rho := fun y : E => ENNReal.ofReal (chartDensityOnE g α y)
  have hinv : AEMeasurable (extChartAt I α).symm
      (((modelHaar (E := E)).restrict (extChartAt I α).target).withDensity Rho) :=
    (aemeasurable_extChartAt_symm_restrict_target (I := I) α).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hset : (extChartAt I α).symm ⁻¹' W ∩ (extChartAt I α).target = A := by
    ext y
    constructor
    · rintro ⟨hy, hyt⟩
      change (extChartAt I α).symm y ∈ (chartAt H α).source ∧
        extChartAt I α ((extChartAt I α).symm y) ∈ A at hy
      simpa only [(extChartAt I α).right_inv hyt] using hy.2
    · intro hy
      have hyt := hAs hy
      refine ⟨⟨?_, ?_⟩, hyt⟩
      · simpa only [extChartAt_source_eq_chartAt_source] using (extChartAt I α).map_target hyt
      · change extChartAt I α ((extChartAt I α).symm y) ∈ A
        rwa [(extChartAt I α).right_inv hyt]
  have hvolE : (riemannianVolumeMeasure I M g).restrict W =
      Measure.map (extChartAt I α).symm (μE.withDensity Rho) := by
    rw [hvol, chartLocalMeasure_def]
    change (Measure.map (extChartAt I α).symm
      (((modelHaar (E := E)).restrict (extChartAt I α).target).withDensity Rho)).restrict W = _
    rw [Measure.restrict_map_of_aemeasurable hinv hW.measurableSet,
      restrict_withDensity', Measure.restrict_restrict'
        (measurableSet_extChartAt_target (I := I) α), hset]
  let em := e.toHomeomorph.toMeasurableEquiv
  have hvolMap : Measure.map em μE = (volume : Measure Eucl).restrict O :=
    ((show MeasurePreserving em (modelHaar (E := E)) volume from
      ⟨em.measurable, map_toEuclidean_modelHaar_eq_volume⟩).restrict_preimage
        hO.measurableSet).map_eq
  have hρE : AEMeasurable Rho μE := by
    apply AEMeasurable.ennreal_ofReal
    apply ((chartDensityOnE_contDiffOn g α).continuousOn.mono hAs).aemeasurable
      (hO.preimage e.continuous).measurableSet
  have hmap : Measure.map em (μE.withDensity Rho) =
      ((volume : Measure Eucl).restrict O).withDensity (fun y =>
        ENNReal.ofReal (densityOnEuclid g α y)) := by
    apply Measure.ext_of_lintegral
    intro F hF
    rw [em.measurableEmbedding.lintegral_map]
    change (∫⁻ y, (F ∘ em) y ∂μE.withDensity Rho) = _
    rw [lintegral_withDensity_eq_lintegral_mul₀ hρE (hF.comp em.measurable).aemeasurable,
      lintegral_withDensity_eq_lintegral_mul₀ hρ.ennreal_ofReal hF.aemeasurable]
    have hm : AEMeasurable (fun y => ENNReal.ofReal (densityOnEuclid g α y) * F y)
        (Measure.map em μE) := by
      rw [hvolMap]
      exact hρ.ennreal_ofReal.mul hF.aemeasurable
    have ha := lintegral_map' hm em.measurable.aemeasurable
    rw [hvolMap] at ha
    refine (lintegral_congr_ae (Eventually.of_forall fun y => ?_)).trans ha.symm
    change Rho y * F (em y) = ENNReal.ofReal (densityOnEuclid g α (e y)) * F (em y)
    have he := (toEuclidean (E := E)).symm_apply_apply y
    simp only [Rho, densityOnEuclid, chartDensityOnE]
    rw [show (toEuclidean (E := E)).symm (e y) = y from he]
  change (riemannianVolumeMeasure I M g).restrict W =
    Measure.map κ ((volume.restrict O).withDensity
      (fun y => ENNReal.ofReal (densityOnEuclid g α y)))
  rw [← hmap, hvolE]
  have hκ' : AEMeasurable κ (Measure.map em (μE.withDensity Rho)) := by
    rw [hmap]
    exact hκ.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [AEMeasurable.map_map_of_aemeasurable hκ' em.measurable.aemeasurable]
  congr 1
  funext y
  change (extChartAt I α).symm y = (extChartAt I α).symm (e.symm (e y))
  rw [e.symm_apply_apply]



private theorem chartComponentMeasurable
    (g : SmoothRiemannianMetric I M) (G : M → E) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (i : Idx) (hP : MemLp (Chart.chartPushedRaw I α
      (fun x => g.inner x (G x) (chartBasisVecFiber (I := I) α i x)))
      2 (volume.restrict O)) :
    AEStronglyMeasurable (fun x => g.inner x (G x) (chartBasisVecFiber (I := I) α i x))
      ((riemannianVolumeMeasure I M g).restrict
        ((chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O)) := by
  let e := toEuclidean (E := E)
  let ξ := fun x : M => e (extChartAt I α x)
  let κ := fun y : Eucl => (extChartAt I α).symm (e.symm y)
  let W := (chartAt H α).source ∩ ξ ⁻¹' O
  let ν : Measure Eucl := volume.restrict O
  let σ := ν.withDensity (fun y => ENNReal.ofReal (densityOnEuclid g α y))
  let μW := (riemannianVolumeMeasure I M g).restrict W
  obtain ⟨hW, _, hcoord, hκ, hmap⟩ := localChartVolume g α hO hOc hOs
  have hac : σ ≪ ν := withDensity_absolutelyContinuous _ _
  have hκσ : AEMeasurable κ σ := hκ.mono_ac hac
  have hξ : AEMeasurable ξ μW := by
    refine (e.continuous.comp_continuousOn (continuousOn_extChartAt α)).mono ?_
      |>.aemeasurable hW.measurableSet
    intro x hx
    simpa only [extChartAt_source_eq_chartAt_source] using hx.1
  have hinv : ξ ∘ κ =ᵐ[σ] id := by
    filter_upwards [hac.ae_le (ae_restrict_mem hO.measurableSet)] with y hy
    exact (hcoord y hy).2.2
  have hmap' : Measure.map ξ μW = σ := by
    have hm : μW = Measure.map κ σ := hmap
    rw [hm] at hξ ⊢
    rw [AEMeasurable.map_map_of_aemeasurable hξ hκσ, Measure.map_congr hinv, Measure.map_id]
  let P := fun x => g.inner x (G x) (chartBasisVecFiber (I := I) α i x)
  have hpξ : AEStronglyMeasurable ((Chart.chartPushedRaw I α P) ∘ ξ) μW :=
    AEStronglyMeasurable.comp_aemeasurable
      (hmap'.symm ▸ hP.aestronglyMeasurable.mono_ac hac) hξ
  apply hpξ.congr
  filter_upwards [ae_restrict_mem hW.measurableSet] with x hx
  have hx' : x ∈ (extChartAt I α).source := by
    simpa only [extChartAt_source_eq_chartAt_source] using hx.1
  change Chart.chartPushedRaw I α P (ξ x) = P x
  rw [Chart.chartPushedRaw_apply_of_mem α P (hOs (subset_closure hx.2))]
  change P ((extChartAt I α).symm (e.symm (e (extChartAt I α x)))) = P x
  rw [e.symm_apply_apply, (extChartAt I α).left_inv hx']

private theorem pairingMeasurable [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : M → E}
    (h : ScalarLocalWeakGradientInput g u G)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    AEStronglyMeasurable (fun x => g.inner x (G x) (X x))
      (riemannianVolumeMeasure I M g) := by
  classical
  let μ := riemannianVolumeMeasure I M g
  obtain ⟨S, hS, hc, hp⟩ := exists_countable_chartBall_cover (I := I) (M := M)
  let _ := hS.toEncodable
  have hlocal (p : S) : AEStronglyMeasurable (fun x => g.inner x (G x) (X x))
      (μ.restrict (chartBallDomain I p.val.1 p.val.2)) := by
    obtain ⟨_, hO, hOc, hOs, hW, _⟩ := hp p.val p.property
    have hm (i : Idx) := chartComponentMeasurable g G p.val.1 hO hOc hOs i
      (h p.val.1 (chartBall I p.val.1 p.val.2) hO hOc hOs i).1
    have hC (i : Idx) : AEStronglyMeasurable (chartCoeff (I := I) p.val.1 X i)
        (μ.restrict (chartBallDomain I p.val.1 p.val.2)) := by
      apply ((chartCoeff_contMDiffOn p.val.1 X i).continuousOn.mono ?_).aestronglyMeasurable
        hW.measurableSet
      intro x hx
      simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source_eq_chartAt_source]
        using hx.1
    have hs := Finset.aestronglyMeasurable_fun_sum Finset.univ
      (fun i _ => (hC i).mul (hm i))
    apply hs.congr
    filter_upwards [ae_restrict_mem hW.measurableSet] with x hx
    have hb : x ∈ (trivializationAt E (TangentSpace I) p.val.1).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source_eq_chartAt_source]
        using hx.1
    rw [chartCoeff_recompose p.val.1 X hb]
    simp only [map_sum, map_smul, smul_eq_mul, Pi.mul_apply]
  have hm := AEStronglyMeasurable.iUnion hlocal
  have hc' : (⋃ p : S, chartBallDomain I p.val.1 p.val.2) = univ := by
    simpa only [iUnion_subtype] using hc
  simpa only [hc', Measure.restrict_univ] using hm

private theorem compactIntegrabilities [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : M → E}
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hG : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (h : ScalarLocalWeakGradientInput g u G)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : HasCompactSupport (fun x : M => (X x : E))) :
    Integrable (fun x => g.inner x (G x) (X x)) (riemannianVolumeMeasure I M g) ∧
      Integrable (fun x => u x * divergenceG (I := I) g X x)
        (riemannianVolumeMeasure I M g) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hs : HasCompactSupport (fun x => Real.sqrt (g.inner x (X x) (X x))) := by
    apply hX.mono
    intro x hx
    contrapose! hx
    have hz : X x = (0 : TangentSpace I x) := Function.notMem_support.mp hx
    apply Function.notMem_support.mpr
    simp only [hz, map_zero, Real.sqrt_zero]
  have hXn : MemLp (fun x => Real.sqrt (g.inner x (X x) (X x))) 2
      (riemannianVolumeMeasure I M g) :=
    (Real.continuous_sqrt.comp
      (TangentBundle.continuous_g_inner_of_smooth_sections g X X)).memLp_of_hasCompactSupport hs
  refine ⟨(hG.integrable_mul hXn).mono' (pairingMeasurable h X) ?_, ?_⟩
  · filter_upwards with x
    rw [Real.norm_eq_abs]
    exact EquivalenceReverse.abs_g_inner_le_sqrt_mul_sqrt g x (G x) (X x)
  · have hd : MemLp (divergenceG (I := I) g X) 2 (riemannianVolumeMeasure I M g) :=
      (divergence_g_contMDiff g X).continuous.memLp_of_hasCompactSupport
        (hasCompactSupport_divergence_g g hX)
    exact hu.integrable_mul hd

private lemma localScalarMemLp
    {g : SmoothRiemannianMetric I M} {u : M → ℝ}
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g)) (α : M) {O : Set Eucl}
    (hO : MeasurableSet O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    MemLp (Chart.chartPushedRaw I α u) 2 (volume.restrict O) := by
  let U := hu.toLp u
  have h₁ := chartRestrictionLp_coeFn g α hO hOc hOs 2 U
  have h₂ := ae_chartInverse_of_ae g α hO hOc hOs hu.coeFn_toLp
  apply MemLp.ae_eq (hf_Lp := Lp.memLp (chartRestrictionLp g α hO hOc hOs 2 U))
  filter_upwards [h₁, h₂, ae_restrict_mem hO] with z hz₁ hz₂ hz
  rw [hz₁, hz₂, Chart.chartPushedRaw_apply_of_mem α u (hOs (subset_closure hz))]


private theorem chartIntegral
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {f : M → ℝ} (hf : AEStronglyMeasurable f (riemannianVolumeMeasure I M g))
    (hzero : ∀ x ∉ ((chartAt H α).source ∩
      (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O), f x = 0) :
    (∫ x, f x ∂riemannianVolumeMeasure I M g) =
      ∫ y in O, densityOnEuclid g α y *
        f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  let W := (chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O
  let μ := riemannianVolumeMeasure I M g
  let ν : Measure Eucl := volume.restrict O
  let ρ := densityOnEuclid g α
  let σ := ν.withDensity (fun y => ENNReal.ofReal (ρ y))
  obtain ⟨_, hρ, hcoord, hκ, hm⟩ := localChartVolume g α hO hOc hOs
  have hκσ : AEMeasurable κ σ := hκ.mono_ac (withDensity_absolutelyContinuous _ _)
  have hma : μ.restrict W = Measure.map κ σ := hm
  have hmeas : AEStronglyMeasurable f (Measure.map κ σ) := hma ▸ hf.restrict
  calc
    _ = ∫ x, f x ∂μ.restrict W := (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ = ∫ y, f (κ y) ∂σ := by rw [hma, integral_map hκσ hmeas]
    _ = ∫ y, ρ y * f (κ y) ∂ν := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hρ.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
      rw [ENNReal.toReal_ofReal (hcoord y hy).1.le, smul_eq_mul]

omit [T2Space M] [SigmaCompactSpace M] in
private theorem supportedChartTest
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOs : O ⊆ Chart.chartTargetEuclid (I := I) α)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : HasCompactSupport (fun x : M => (X x : E)))
    (hs : tsupport (fun x : M => (X x : E)) ⊆ (chartAt H α).source ∩
        (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O)
    (i : Idx) :
    let c := fun y : Eucl => chartCoeffOnE (I := I) α X i
      ((toEuclidean (E := E)).symm y) * densityOnEuclid g α y
    let ψ := O.indicator c
    ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ O := by
  classical
  dsimp only
  let e := toEuclidean (E := E)
  let ξ := fun x : M => e (extChartAt I α x)
  let K := ξ '' tsupport (fun x : M => (X x : E))
  let c := fun y : Eucl => chartCoeffOnE (I := I) α X i (e.symm y) * densityOnEuclid g α y
  let ψ := O.indicator c
  have hξ : ContinuousOn ξ (tsupport (fun x : M => (X x : E))) := by
    refine (e.continuous.comp_continuousOn (continuousOn_extChartAt α)).mono ?_
    intro x hx
    simpa only [extChartAt_source_eq_chartAt_source] using (hs hx).1
  have hK : IsCompact K := hX.image_of_continuousOn hξ
  have hKO : K ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hs hx).2
  have hsupp : tsupport ψ ⊆ K := by
    apply closure_minimal ?_ hK.isClosed
    intro y hy
    have hyO : y ∈ O := by
      by_contra hn
      exact (Function.mem_support.mp hy) (indicator_of_notMem hn c)
    have hyt : e.symm y ∈ (extChartAt I α).target := by
      have h := hOs hyO
      rwa [Chart.chartTargetEuclid_eq_preimage_symm (I := I) α] at h
    let x := (extChartAt I α).symm (e.symm y)
    have hx : x ∈ (extChartAt I α).source := (extChartAt I α).map_target hyt
    have hxb : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source_eq_chartAt_source]
        using hx
    refine ⟨x, subset_tsupport _ ?_, ?_⟩
    · apply Function.mem_support.mpr
      intro hz
      have hz' : X x = (0 : TangentSpace I x) := hz
      have hcz : chartCoeff (I := I) α X i x = 0 := by
        rw [chartCoeff_def, hz']
        have hz'' := ((trivializationAt E (TangentSpace I) α).linear ℝ hxb).map_zero
        change ((trivializationAt E (TangentSpace I) α) ⟨x, (0 : TangentSpace I x)⟩).2 =
          (0 : E) at hz''
        rw [hz'']
        simp
      exact (Function.mem_support.mp hy) (by
        rw [show ψ y = c y from indicator_of_mem hyO c]
        change chartCoeff (I := I) α X i x * densityOnEuclid g α y = 0
        rw [hcz, zero_mul])
    · change e (extChartAt I α ((extChartAt I α).symm (e.symm y))) = y
      rw [(extChartAt I α).right_inv hyt, e.apply_symm_apply]
  have hsO := hsupp.trans hKO
  have hcd : ContDiffOn ℝ ∞ c O := by
    apply (chartCoeffOnE_mul_chartDensityOnE_contDiffOn g α X i).comp
      e.symm.contDiff.contDiffOn
    intro y hy
    have h := hOs hy
    rwa [Chart.chartTargetEuclid_eq_preimage_symm (I := I) α] at h
  have hψd : ContDiffOn ℝ ∞ ψ O :=
    hcd.congr (fun y hy => indicator_of_mem hy c)
  exact ⟨hψd.contDiff_of_tsupport_subset hO hsO,
    hK.of_isClosed_subset (isClosed_tsupport _) hsupp, hsO⟩

private theorem localWeakLaw [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : M → E}
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hG : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (h : ScalarLocalWeakGradientInput g u G)
    (α : M) {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : HasCompactSupport (fun x : M => (X x : E)))
    (hs : tsupport (fun x : M => (X x : E)) ⊆ (chartAt H α).source ∩
        (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O) :
    (∫ x, g.inner x (G x) (X x) ∂riemannianVolumeMeasure I M g) =
      -∫ x, u x * divergenceG (I := I) g X x ∂riemannianVolumeMeasure I M g := by
  classical
  let e := toEuclidean (E := E)
  let κ := fun y : Eucl => (extChartAt I α).symm (e.symm y)
  let W := (chartAt H α).source ∩ (fun x => e (extChartAt I α x)) ⁻¹' O
  let ρ := densityOnEuclid g α
  let ν : Measure Eucl := volume.restrict O
  let U := Chart.chartPushedRaw I α u
  let P := fun i : Idx => Chart.chartPushedRaw I α
    (fun x => g.inner x (G x) (chartBasisVecFiber (I := I) α i x))
  let c := fun (i : Idx) (y : Eucl) => chartCoeffOnE (I := I) α X i (e.symm y) * ρ y
  let ψ := fun i => O.indicator (c i)
  let dψ := fun (i : Idx) y => fderiv ℝ (ψ i) y (EuclideanSpace.single i 1)
  have hψ (i : Idx) : ContDiff ℝ ∞ (ψ i) ∧ HasCompactSupport (ψ i) ∧
      tsupport (ψ i) ⊆ O :=
    supportedChartTest g α hO (subset_closure.trans hOs) X hX hs i
  have hint := compactIntegrabilities hu hG h X hX
  obtain ⟨_, _, hκ, _, _⟩ := localChartVolume g α hO hOc hOs
  have hpair := chartIntegral g α hO hOc hOs hint.1.aestronglyMeasurable
    (f := fun x => g.inner x (G x) (X x)) (by
      intro x hx
      have hz : X x = (0 : TangentSpace I x) :=
        Function.notMem_support.mp (fun hx' => hx (hs (subset_tsupport _ hx')))
      rw [hz, map_zero])
  have hdiv := chartIntegral g α hO hOc hOs hint.2.aestronglyMeasurable
    (f := fun x => u x * divergenceG (I := I) g X x) (by
      intro x hx
      have hz := Function.notMem_support.mp
        (fun hx' => hx (hs (support_divergence_g_subset g X hx')))
      change divergenceG (I := I) g X x = 0 at hz
      rw [hz, mul_zero])
  have hpairAE : (fun y => ρ y * g.inner (κ y) (G (κ y)) (X (κ y))) =ᵐ[ν]
      fun y => ∑ i, P i y * ψ i y := by
    filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
    have hx : κ y ∈ W := (hκ y hy).2.1
    have hb : κ y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source_eq_chartAt_source]
        using hx.1
    rw [chartCoeff_recompose α X hb]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [P, ψ]
    rw [indicator_of_mem hy, Chart.chartPushedRaw_apply_of_mem α _ (hOs (subset_closure hy))]
    change ρ y * (chartCoeff (I := I) α X i (κ y) *
      g.inner (κ y) (G (κ y)) (chartBasisVecFiber (I := I) α i (κ y))) =
      g.inner (κ y) (G (κ y)) (chartBasisVecFiber (I := I) α i (κ y)) *
        (chartCoeff (I := I) α X i (κ y) * ρ y)
    ring
  have hdivAE : (fun y => ρ y * (u (κ y) * divergenceG (I := I) g X (κ y))) =ᵐ[ν]
      fun y => ∑ i, U y * dψ i y := by
    filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
    have hx : κ y ∈ W := (hκ y hy).2.1
    have hyt : e.symm y ∈ (extChartAt I α).target := by
      have hh := hOs (subset_closure hy)
      rwa [Chart.chartTargetEuclid_eq_preimage_symm (I := I) α] at hh
    have hh := localDivergence_eq_sum_fderiv g α X hyt
    change localDivergence (I := I) g α X (κ y) =
      (∑ i, fderiv ℝ (c i) (e (e.symm y)) (EuclideanSpace.single i 1)) / ρ y at hh
    rw [e.apply_symm_apply] at hh
    have hd (i : Idx) : fderiv ℝ (c i) y = fderiv ℝ (ψ i) y := by
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [hO.mem_nhds hy] with z hz
      exact (indicator_of_mem hz (c i)).symm
    simp only [hd] at hh
    rw [voss_weyl_divergence_formula g α X hx.1, hh]
    have hUy : U y = u (κ y) := Chart.chartPushedRaw_apply_of_mem α u (hOs (subset_closure hy))
    rw [hUy, ← Finset.mul_sum]
    calc
      _ = ((∑ i, dψ i y) / ρ y * ρ y) * u (κ y) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ (hκ y hy).1.ne', mul_comm]
  have hU : MemLp U 2 ν := localScalarMemLp hu α hO.measurableSet hOc hOs
  have hP (i : Idx) : MemLp (P i) 2 ν := (h α O hO hOc hOs i).1
  have hψ2 (i : Idx) : MemLp (ψ i) 2 ν :=
    ((hψ i).1.continuous.memLp_of_hasCompactSupport (hψ i).2.1).restrict O
  have hdψ2 (i : Idx) : MemLp (dψ i) 2 ν := by
    have hc : Continuous (dψ i) :=
      ((hψ i).1.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hc.memLp_of_hasCompactSupport ((hψ i).2.1.fderiv_apply (𝕜 := ℝ) _)).restrict O
  have hpEq (i : Idx) : (∫ y, U y * dψ i y ∂ν) = -∫ y, P i y * ψ i y ∂ν :=
    (h α O hO hOc hOs i).2 (ψ i) (hψ i).1 (hψ i).2.1 (hψ i).2.2
  rw [hpair, hdiv, integral_congr_ae hpairAE, integral_congr_ae hdivAE]
  rw [integral_finsetSum Finset.univ (f := fun i y => P i y * ψ i y)
      (fun i _ => (hP i).integrable_mul (hψ2 i)),
    integral_finsetSum Finset.univ (f := fun i y => U y * dψ i y)
      (fun i _ => hU.integrable_mul (hdψ2 i))]
  simp only [hpEq, Finset.sum_neg_distrib, neg_neg]

omit [T2Space M] [SigmaCompactSpace M] in
private theorem divergenceSum [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    {n : ℕ} (V : Fin n → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x : M) (s : Finset (Fin n)) :
    divergenceG (I := I) g (∑ i ∈ s, V i) x = ∑ i ∈ s, divergenceG (I := I) g (V i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using divergence_g_zero (I := I) g x
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, divergence_g_add, ih]

private theorem globalWeakLaw [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : M → E}
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hG : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (h : ScalarLocalWeakGradientInput g u G)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : HasCompactSupport (fun x : M => (X x : E))) :
    (∫ x, g.inner x (G x) (X x) ∂riemannianVolumeMeasure I M g) =
      -∫ x, u x * divergenceG (I := I) g X x ∂riemannianVolumeMeasure I M g := by
  classical
  let μ := riemannianVolumeMeasure I M g
  obtain ⟨N, α, O, θ, V, _, hXsub, _, hpiece, hsum⟩ :=
    exists_smooth_compact_chart_partition (I := I) hX isOpen_univ (subset_univ _)
  let Y (i : Fin N) := smoothSmul (I := I) (θ i) (hpiece i).2.2.2.2.1 X
  have hYsub (i : Fin N) : tsupport (fun x : M => (Y i x : E)) ⊆ tsupport (θ i) := by
    apply closure_mono
    intro x hx
    by_contra! hz
    apply (Function.mem_support.mp hx)
    change ((θ i x) • X x : E) = 0
    rw [Function.notMem_support.mp hz, zero_smul]
  have hYc (i : Fin N) : HasCompactSupport (fun x : M => (Y i x : E)) :=
    (hpiece i).2.2.2.2.2.1.of_isClosed_subset (isClosed_tsupport _) (hYsub i)
  have hYs (i : Fin N) : tsupport (fun x : M => (Y i x : E)) ⊆ (chartAt H (α i)).source ∩
      (fun x => toEuclidean (extChartAt I (α i) x)) ⁻¹' O i := by
    simpa only [extChartAt_source_eq_chartAt_source] using
      (hYsub i).trans (hpiece i).2.2.2.2.2.2.1
  have heval (x : M) : (∑ i, Y i) x = ∑ i, Y i x := by
    let ev : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ →+ TangentSpace I x :=
      ⟨⟨fun Z => Z x, rfl⟩, fun _ _ => rfl⟩
    exact map_sum ev Y Finset.univ
  have hsumX : (∑ i, Y i) = X := by
    ext x
    rw [heval]
    change (∑ i, (θ i x) • X x) = X x
    rw [← Finset.sum_smul]
    by_cases hx : x ∈ V
    · rw [hsum x hx, one_smul]
    · have hz : X x = (0 : TangentSpace I x) :=
        Function.notMem_support.mp (fun hx' => hx (hXsub (subset_tsupport _ hx')))
      rw [hz, smul_zero]
  have hP (i : Fin N) : Integrable (fun x => g.inner x (G x) (Y i x)) μ :=
    (compactIntegrabilities hu hG h (Y i) (hYc i)).1
  have hD (i : Fin N) : Integrable (fun x => u x * divergenceG (I := I) g (Y i) x) μ :=
    (compactIntegrabilities hu hG h (Y i) (hYc i)).2
  have hLoc (i : Fin N) :
      (∫ x, g.inner x (G x) (Y i x) ∂μ) = -∫ x, u x * divergenceG (I := I) g (Y i) x ∂μ :=
    localWeakLaw hu hG h (α i) (hpiece i).1 (hpiece i).2.1 (hpiece i).2.2.1
      (Y i) (hYc i) (hYs i)
  have hPair (x : M) : g.inner x (G x) (X x) = ∑ i, g.inner x (G x) (Y i x) := by
    rw [← hsumX, heval, map_sum]
  have hDiv (x : M) : u x * divergenceG (I := I) g X x =
      ∑ i, u x * divergenceG (I := I) g (Y i) x := by
    rw [← hsumX, divergenceSum g Y x Finset.univ, Finset.mul_sum]
  have hPairInt : (∫ x, g.inner x (G x) (X x) ∂μ) =
      ∑ i, ∫ x, g.inner x (G x) (Y i x) ∂μ := by
    rw [integral_congr_ae (Eventually.of_forall hPair), integral_finsetSum]
    exact fun i _ => hP i
  have hDivInt : (∫ x, u x * divergenceG (I := I) g X x ∂μ) =
      ∑ i, ∫ x, u x * divergenceG (I := I) g (Y i) x ∂μ := by
    rw [integral_congr_ae (Eventually.of_forall hDiv), integral_finsetSum]
    exact fun i _ => hD i
  rw [hPairInt, hDivInt]
  simp only [hLoc, Finset.sum_neg_distrib]

/-- The same raw tangent field satisfying the chartwise scalar weak partial laws
realizes the physical intrinsic weak gradient. -/
theorem scalarLocalWeakGradient [I.Boundaryless] :
    ScalarLocalWeakGradientFullProp (I := I) (M := M) := by
  intro g u G hu hG h
  have hNative : HasWeakRiemannianGradLp g u G :=
    ⟨pairingMeasurable h, fun X hX => globalWeakLaw hu hG h X hX⟩
  exact ⟨hNative, fun X hX => compactIntegrabilities hu hG h X hX, hu, G, hNative, hG⟩

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
