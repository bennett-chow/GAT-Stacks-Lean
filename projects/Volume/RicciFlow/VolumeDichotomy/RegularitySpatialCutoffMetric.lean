/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ModelCaloricPotential
import DifferentialGeometry.Geometry.Metric.ParameterPullbackFamily
import RicciFlow.Analysis.Heat.EvolvingLocallySmooth

/-! # Genuine smooth metric slabs for the scaled noncompact canonical shrinker -/
noncomputable section
open Bundle Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

private def regularityScaleFamily (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (Q t : ℝ) : SmoothRiemannianMetric 𝓘(ℝ, E) M :=
  if h : t < Q then scaleMetric (Q-t) (sub_pos.mpr h) g else g

omit [FiniteDimensional ℝ E] [T2Space M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  [SigmaCompactSpace M] [ConnectedSpace M] in
private theorem regularityScaleFamily_inner {Q t : ℝ} (ht : t < Q) (x : M)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    (regularityScaleFamily g Q t).inner x v w = (Q-t)*g.inner x v w := by
  simp only [regularityScaleFamily,ht,↓reduceDIte,scaleMetric_inner]

omit [T2Space M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  [SigmaCompactSpace M] [ConnectedSpace M] in
private theorem regularityScaleFamily_smooth {D : RealTimeInterval} {Q : ℝ}
    (hD : D.carrier ⊆ Iio Q) : MetricFamilySmoothOn D (regularityScaleFamily g Q) where
  coeff x X Y := by
    have h : ContDiffOn ℝ ∞ (fun t : ℝ => (Q-t)*g.inner x X Y) D.regular :=
      ((contDiff_const.sub contDiff_id).mul contDiff_const).contDiffOn
    exact h.congr fun t ht => regularityScaleFamily_inner (hD (D.regular_subset ht)) x X Y
  coeff_cont x X Y := by
    have h : ContinuousOn (fun t : ℝ => (Q-t)*g.inner x X Y) D.carrier :=
      ((continuous_const.sub continuous_id).mul continuous_const).continuousOn
    exact h.congr fun t ht => regularityScaleFamily_inner (hD ht) x X Y
  metricTensor_cont := by
    apply metricTensorCont_of_chartGram
    intro x₀ i j
    have h1 := (chartGramMatrix_entry_contMDiffOn (I := 𝓘(ℝ, E)) g x₀ i j).continuousOn
    have h2 : ContinuousOn (fun q : {t : ℝ // t ∈ D.carrier} × M =>
        (Q-(q.1 : ℝ))*chartGramMatrix (I := 𝓘(ℝ, E)) g x₀ q.2 i j)
        {q | q.2 ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet} :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).continuousOn).mul
        (h1.comp continuous_snd.continuousOn fun q hq => hq)
    refine h2.congr fun q _ => ?_
    simp only [chartGramMatrix,Matrix.of_apply]
    exact regularityScaleFamily_inner (hD q.1.2) _ _ _
  frameCompSmooth := by
    intro Idx _ frame u hframe i j
    have hinner := CovariantDerivative.metric_inner_contMDiffOn_frame g frame hframe i j
    have hscale : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
        (fun p : ℝ × M => Q-p.1) (D.regular ×ˢ u) :=
      (contMDiff_const.sub contMDiff_fst).contMDiffOn
    have h := hscale.mul (hinner.comp contMDiffOn_snd fun p hp => hp.2)
    refine h.congr fun p hp => ?_
    exact regularityScaleFamily_inner (hD (D.regular_subset hp.1)) _ _ _

omit [T2Space M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  [SigmaCompactSpace M] [ConnectedSpace M] in
private theorem regularity_metric_family_congr {D : RealTimeInterval}
    {G G' : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} (hG : MetricFamilySmoothOn D G)
    (he : ∀ t ∈ D.carrier, G t = G' t) : MetricFamilySmoothOn D G' where
  coeff x X Y := (hG.coeff x X Y).congr fun t ht =>
    (congrArg (fun m : SmoothRiemannianMetric 𝓘(ℝ, E) M => m.inner x X Y)
      (he t (D.regular_subset ht))).symm
  coeff_cont x X Y := (hG.coeff_cont x X Y).congr fun t ht =>
    (congrArg (fun m : SmoothRiemannianMetric 𝓘(ℝ, E) M => m.inner x X Y) (he t ht)).symm
  metricTensor_cont := tensor0SFamilyContinuousOnSet.congr hG.metricTensor_cont fun t ht x => by
    rw [he t ht]
  frameCompSmooth := by
    intro Idx _ frame u hframe i j
    exact (hG.frameCompSmooth frame hframe i j).congr fun p hp =>
      (congrArg (fun m : SmoothRiemannianMetric 𝓘(ℝ, E) M =>
        m.inner p.2 (frame i p.2) (frame j p.2)) (he p.1 (D.regular_subset hp.1))).symm

/-- Smoothness of the actual scaled canonical metric on every slab below Q.
Completeness is supplied by the original normalized soliton, without compactness of M. -/
theorem localSignScaledMetric_metricFamilySmoothOn
    (hn : normalizedGradientRicciSoliton g f) {Q a b : ℝ} (hQ : 0 < Q)
    (hab : a ≤ b) (hb : b < Q) :
    MetricFamilySmoothOn (RealTimeInterval.closed a b hab) (localSignScaledMetric hn Q hQ) := by
  have haD : a ∈ Ioo (a-1) ((b+Q)/2) := ⟨by linarith,by linarith⟩
  let D := RealTimeInterval.openInterval (a-1) ((b+Q)/2) a haD
  have hD : D.carrier ⊆ Iio Q := by
    intro t ht
    change a-1 < t ∧ t < (b+Q)/2 at ht
    change t < Q
    linarith only [ht.2,hb]
  let Φ := fun t => canonicalFlowDiffeomorph g f 1 hn.1 hn.2.1 (canonicalFlowParameter 1 (t/Q))
  have hΦ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × M => Φ p.1 p.2) (Iio Q ×ˢ univ) := by
    intro p hp
    have hc := canonicalFlowMap_contMDiffAt g f 1 hn.1 hn.2.1
      (localSign_time_mem hQ hp.1) p.2
    have hh := hc.comp p ((contMDiffAt_fst.div_const Q).prodMk contMDiffAt_snd)
    exact (hh.congr_of_eventuallyEq (Eventually.of_forall fun _ => by
      simp only [Φ,canonicalFlowDiffeomorph_apply,Function.comp_apply])).contMDiffWithinAt
  have hpb := DifferentialGeometry.Geometry.metricFamilySmoothOn_parameterPullback
    (regularityScaleFamily_smooth (g := g) hD) isOpen_Iio hΦ D rfl (fun t ht => ⟨hD ht,ht⟩)
  have hsmooth : MetricFamilySmoothOn D (localSignScaledMetric hn Q hQ) := by
    apply regularity_metric_family_congr hpb
    intro t ht
    have ht' := localSign_time_mem hQ (hD ht)
    ext x v w
    simp only [Diffeomorph.pullbackMetric_inner,regularityScaleFamily_inner (hD ht)]
    change _ = (scaleMetric Q hQ (scalarCanonicalMetric hn (t/Q))).inner x v w
    rw [scaleMetric_inner]
    unfold scalarCanonicalMetric
    rw [canonicalMetricFamily_eq _ _ _ _ _ ht']
    simp only [canonicalMetric,Diffeomorph.pullbackMetric_inner,scaleMetric_inner,one_mul,Φ]
    field_simp [hQ.ne']
  refine ⟨?_,?_,?_,?_⟩
  · intro x v w
    exact (hsmooth.coeff x v w).mono fun t ht => by
      exact ⟨by linarith only [ht.1],by linarith only [ht.2,hb]⟩
  · intro x v w
    exact (hsmooth.coeff_cont x v w).mono fun t ht => by
      exact ⟨by linarith only [ht.1],by linarith only [ht.2,hb]⟩
  · exact hsmooth.metricTensor_cont.mono fun t ht =>
      ⟨by linarith only [ht.1],by linarith only [ht.2,hb]⟩
  · intro Idx _ frame u hframe i j
    exact (hsmooth.frameCompSmooth frame hframe i j).mono fun p hp =>
      ⟨⟨by linarith only [hp.1.1],by linarith only [hp.1.2,hb]⟩,hp.2⟩

/-- The actual metric family satisfies the native local-extension contract used
by kernel and gradient measurability consumers on every closed test band below Q. -/
theorem localSignScaledMetric_locallySmoothOn
    (hn : normalizedGradientRicciSoliton g f) {Q a b : ℝ} (hQ : 0 < Q) (hb : b < Q) :
    MetricFamilyLocallySmoothOn (localSignScaledMetric hn Q hQ) a b := by
  have hg := contMDiffOn_of_forall_metricFamilySmoothOn (g := localSignScaledMetric hn Q hQ)
    isOpen_Iio (fun c d hcd hsub => localSignScaledMetric_metricFamilySmoothOn hn hQ hcd.le
      (hsub ⟨hcd.le,le_rfl⟩))
  exact .of_contMDiffOn hg ((isOpen_Iio.prod isOpen_univ).mem_nhdsSet.2 fun _ hp =>
    ⟨hp.1.2.trans_lt hb,trivial⟩)

end RicciFlow.VolumeDichotomy
