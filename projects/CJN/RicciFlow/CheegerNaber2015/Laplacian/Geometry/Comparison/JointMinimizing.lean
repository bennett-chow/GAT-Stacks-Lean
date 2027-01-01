/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/

import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.MinimizingInteriorUniqueness
import RicciFlow.CheegerNaber2015.Laplacian.Topology.FiberBundle.SecondCountable
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.SigmaCompactEmbedding
import DifferentialGeometry.Geometry.Metric.TangentScaling

/-! Joint Borel geometry of interior minimizing vectors and almost-everywhere
measurability of the canonical minimizing geodesics. This supplies the measurable
selection step used in Cheeger--Colding 1996, Theorem 2.11. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff _root_.Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Geometry.Curvature Geometry.Riemannian.Exponential
open Geometry.Riemannian.Geodesic Geometry.Riemannian.CovariantDerivativeAlong
open Geometry.Riemannian.Variation Integral.Measure


section
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]


private local instance secondCountableTangent : SecondCountableTopology (TangentBundle I M) := by
  let : SecondCountableTopology M := by
    let : SecondCountableTopology H := I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact H M
  exact FiberBundle.secondCountableTopology_totalSpace

private local instance locallyCompactTangent : LocallyCompactSpace (TangentBundle I M) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  exact ChartedSpace.locallyCompactSpace (M × E) (TangentBundle I M)

private local instance borelM : MeasurableSpace M := borel M
private local instance borelSpaceM : BorelSpace M := ⟨rfl⟩
private local instance borelTangent : MeasurableSpace (TangentBundle I M) := borel _
private local instance borelSpaceTangent : BorelSpace (TangentBundle I M) := ⟨rfl⟩

omit [T2Space (TangentBundle I M)] in
/-- The set of all minimizing initial vectors is closed in the actual tangent bundle. -/
theorem isClosed_setOf_mem_segmentDom
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g) :
    IsClosed {v : TangentBundle I M | v.snd ∈ SegmentDom g hEnorm v.proj} := by
  have hb : Continuous (fun v : TangentBundle I M => v.proj) :=
    FiberBundle.continuous_proj E (TangentSpace I)
  have hi : Continuous (fun v : TangentBundle I M => g.inner v.proj v.snd v.snd) := by
    have h := Continuous.clm_bundle_apply₂ (𝕜 := ℝ) (E₃ := fun _ : M => ℝ)
      (F₁ := E) (F₂ := E) (F₃ := ℝ) (g.contMDiff.continuous.comp hb)
      continuous_id continuous_id
    exact (continuous_snd.comp (Bundle.Trivial.homeomorphProd M ℝ).continuous).comp h
  have hx : Continuous (fun v : TangentBundle I M =>
      expMapIntrinsic g hEnorm v.proj v.snd) :=
    (intrinsicExp_smooth g hEnorm).continuous
  have hd : Continuous (fun v : TangentBundle I M =>
      riemannianEDist I v.proj (expMapIntrinsic g hEnorm v.proj v.snd)) := by
    let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) I
    let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
    exact hb.edist hx
  exact isClosed_eq (Real.continuous_sqrt.comp hi)
    (ENNReal.continuousOn_toReal.comp_continuous hd
      (fun v => riemannianEDist_ne_top (I := I) v.proj _))

omit [T2Space (TangentBundle I M)] in
/-- The interior minimizing vectors, jointly over all base points, form a
sigma-compact subset of the tangent bundle. -/
theorem isSigmaCompact_setOf_mem_segmentInt
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g) :
    IsSigmaCompact {v : TangentBundle I M | v.snd ∈ SegmentInt g hEnorm v.proj} := by
  let Q : Set ℚ := {q | (1 : ℝ) < (q : ℝ)}
  let A : ℚ → Set (TangentBundle I M) := fun q =>
    {v | (q : ℝ) • v.snd ∈ SegmentDom g hEnorm v.proj}
  have hA (q : ℚ) : IsClosed (A q) :=
    (isClosed_setOf_mem_segmentDom g hEnorm).preimage
      (Geometry.continuous_tangent_smul continuous_const continuous_id)
  have heq : {v : TangentBundle I M | v.snd ∈ SegmentInt g hEnorm v.proj} =
      ⋃ q ∈ Q, A q := by
    ext v
    constructor
    · rintro ⟨c, hc, hcv⟩
      obtain ⟨q : ℚ, hq1, hqc⟩ := exists_rat_btwn hc
      have hc0 : 0 < c := one_pos.trans hc
      have hs0 : 0 ≤ (q : ℝ) / c := div_nonneg (zero_lt_one.trans hq1).le hc0.le
      have hs1 : (q : ℝ) / c ≤ 1 := (div_le_one hc0).mpr hqc.le
      have hqv : (q : ℝ) • v.snd ∈ SegmentDom g hEnorm v.proj := by
        have h := segmentDom_smul g hEnorm hcv hs0 hs1
        simpa only [smul_smul, div_mul_cancel₀ _ hc0.ne'] using h
      exact mem_iUnion₂.mpr ⟨q, hq1, hqv⟩
    · intro hv
      obtain ⟨q, hq, hvq⟩ := mem_iUnion₂.mp hv
      exact ⟨(q : ℝ), hq, hvq⟩
  rw [heq]
  exact isSigmaCompact_biUnion (to_countable Q) fun q _ =>
    isSigmaCompact_univ.of_isClosed_subset (hA q) (subset_univ _)

omit [T2Space (TangentBundle I M)] in
/-- The exponential map with its base point retained is a measurable embedding
on all interior minimizing vectors. -/
theorem measurableEmbedding_exp_minimizingInterior
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g) :
    MeasurableEmbedding
      (fun v : {v : TangentBundle I M | v.snd ∈ SegmentInt g hEnorm v.proj} =>
        (v.val.proj, expMapIntrinsic g hEnorm v.val.proj v.val.snd)) := by
  let : SecondCountableTopology M := by
    let : SecondCountableTopology H := I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact H M
  let : SigmaCompactSpace {v : TangentBundle I M | v.snd ∈ SegmentInt g hEnorm v.proj} :=
    isSigmaCompact_iff_sigmaCompactSpace.mp (isSigmaCompact_setOf_mem_segmentInt g hEnorm)
  have hc : Continuous
      (fun v : TangentBundle I M => (v.proj, expMapIntrinsic g hEnorm v.proj v.snd)) :=
    (FiberBundle.continuous_proj E (TangentSpace I)).prodMk
      (intrinsicExp_smooth g hEnorm).continuous
  apply (hc.comp continuous_subtype_val).measurableEmbedding_of_sigmaCompact
  rintro ⟨⟨p, v⟩, hv⟩ ⟨⟨q, w⟩, hw⟩ heq
  have hb : p = q := congrArg Prod.fst heq
  subst q
  have hvw : v = w := exp_inj_segmentInt g hEnorm p hv hw (congrArg Prod.snd heq)
  subst w
  rfl

/-- Pairs joined by an interior minimizing initial vector, retaining the
canonical exponential map and its actual minimizing domain. -/
def minimizingPairDomain
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g) :
    Set (M × M) :=
  {pq | pq.2 ∈ (expMapIntrinsic g hEnorm pq.1) '' SegmentInt g hEnorm pq.1}

omit [T2Space (TangentBundle I M)] [ConnectedSpace M] in
private theorem minimizingPairDomain_eq_range
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g) :
    minimizingPairDomain g hEnorm =
      range (fun v : {v : TangentBundle I M | v.snd ∈ SegmentInt g hEnorm v.proj} =>
        (v.val.proj, expMapIntrinsic g hEnorm v.val.proj v.val.snd)) := by
  ext ⟨p, q⟩
  constructor
  · rintro ⟨v, hv, hq⟩
    exact ⟨⟨⟨p, v⟩, hv⟩, Prod.ext rfl hq⟩
  · rintro ⟨⟨⟨p', v⟩, hv⟩, heq⟩
    have hp : p' = p := congrArg Prod.fst heq
    subst p'
    exact ⟨v, hv, congrArg Prod.snd heq⟩

omit [T2Space (TangentBundle I M)] in
/-- The good endpoint pairs form a Borel set in the product manifold. -/
theorem measurableSet_minimizingPairDomain
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g) :
    MeasurableSet (minimizingPairDomain g hEnorm) := by
  rw [minimizingPairDomain_eq_range]
  exact (measurableEmbedding_exp_minimizingInterior g hEnorm).measurableSet_range

/-- Almost every endpoint pair is joined by an interior minimizing vector,
with respect to the actual product Riemannian volume. -/
theorem ae_mem_minimizingPairDomain
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g) :
    ∀ᵐ pq ∂((Integral.Measure.riemannianVolumeMeasure I M g).prod
      (Integral.Measure.riemannianVolumeMeasure I M g)), pq ∈ minimizingPairDomain g hEnorm := by
  let := riemannianVolumeMeasure_sigmaFinite g
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_minimizingPairDomain g hEnorm)).mpr
  apply Filter.Eventually.of_forall
  intro p
  have hnull := segmentCutLocusCandidate_volume_zero g hEnorm p
  exact (measure_eq_zero_iff_ae_notMem.mp hnull).mono fun q hq => by
    simpa only [segmentCutLocusCandidate, mem_compl_iff, not_not,
      minimizingPairDomain, mem_ofPred_eq] using hq

/-- The library's chosen minimizing vector is jointly almost-everywhere
measurable in the actual endpoint product volume. -/
theorem aemeasurable_minimizingVec_totalSpace
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g) :
    AEMeasurable (fun pq : M × M =>
      (⟨pq.1, minimizingVec g hEnorm pq.1 pq.2⟩ : TangentBundle I M))
      ((riemannianVolumeMeasure I M g).prod (riemannianVolumeMeasure I M g)) := by
  let D := {v : TangentBundle I M | v.snd ∈ SegmentInt g hEnorm v.proj}
  let F : D → M × M := fun v =>
    (v.val.proj, expMapIntrinsic g hEnorm v.val.proj v.val.snd)
  have hF : MeasurableEmbedding F := measurableEmbedding_exp_minimizingInterior g hEnorm
  let : Nonempty D := by
    let p : M := Classical.choice (inferInstance : Nonempty M)
    refine ⟨⟨⟨p, 0⟩, 2, by norm_num, ?_⟩⟩
    simpa only [smul_zero] using segmentDom_zero g hEnorm p
  let V : M × M → TangentBundle I M := fun pq => (hF.invFun pq).val
  have hV : Measurable V := measurable_subtype_coe.comp hF.measurable_invFun
  apply hV.aemeasurable.congr
  filter_upwards [ae_mem_minimizingPairDomain g hEnorm] with pq hpq
  rcases pq with ⟨p, q⟩
  obtain ⟨v, hv, hq⟩ := hpq
  change expMapIntrinsic g hEnorm p v = q at hq
  change v ∈ SegmentInt g hEnorm p at hv
  change V (p, q) = (⟨p, minimizingVec g hEnorm p q⟩ : TangentBundle I M)
  rw [← hq]
  have hinv := hF.leftInverse_invFun (⟨⟨p, v⟩, hv⟩ : D)
  change (hF.invFun (F ⟨⟨p, v⟩, hv⟩)).val =
    (⟨p, minimizingVec g hEnorm p (expMapIntrinsic g hEnorm p v)⟩ : TangentBundle I M)
  rw [hinv, minimizingVec_exp_eq_of_mem_segmentInt g hEnorm p hv]

/-- The canonical minimizing geodesic is jointly almost-everywhere measurable
in both endpoints and its real parameter. -/
theorem aemeasurable_minJoin
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g) :
    AEMeasurable (fun z : (M × M) × ℝ => minJoin g hEnorm z.1.1 z.1.2 z.2)
      (((riemannianVolumeMeasure I M g).prod (riemannianVolumeMeasure I M g)).prod
        (volume : Measure ℝ)) := by
  let : SecondCountableTopology M := by
    let : SecondCountableTopology H := I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact H M
  have hv := (aemeasurable_minimizingVec_totalSpace g hEnorm).comp_fst (ν := (volume : Measure ℝ))
  have hs : Continuous (fun z : TangentBundle I M × ℝ =>
      (⟨z.1.proj, z.2 • z.1.snd⟩ : TangentBundle I M)) :=
    Geometry.continuous_tangent_smul continuous_snd continuous_fst
  have he : Continuous (fun z : TangentBundle I M × ℝ =>
      expMapIntrinsic g hEnorm z.1.proj (z.2 • z.1.snd)) :=
    (intrinsicExp_smooth g hEnorm).continuous.comp hs
  have hm := he.measurable.comp_aemeasurable (hv.prodMk measurable_snd.aemeasurable)
  convert hm using 1
  funext z
  exact (intrinsicGeodesic_smul g hEnorm z.1.1
    (minimizingVec g hEnorm z.1.1 z.1.2) z.2).symm

end
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
