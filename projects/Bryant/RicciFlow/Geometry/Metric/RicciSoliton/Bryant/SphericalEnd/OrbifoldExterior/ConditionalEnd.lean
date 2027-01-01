/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldExterior.Superlevel
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.ModelOneEnd
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Chart.OrbifoldLevel
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Chart.RestrictNecks
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldExterior.RegularInfinity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldExterior.LocalIsometryEstimates
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SpatialSmoothInput

/-! # The orbifold spherical-end contract from original spatial limits

Raw cylindrical curvature ratios give potential exhaustion and force sufficiently
high levels into the regular locus. A whole transverse spherical neck starts the
normal flow there. Local scalar-curvature-scale charts then give the angular and
volume estimates. Both forms of chart input are taken on the actual open
submanifold with the original metric, before Hamilton normalization.
-/
noncomputable section
open Set Filter Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.CheegerGromovCompactness BryantBlueprint
namespace BryantOrbifold
universe u
variable {X : Type u} [TopologicalSpace X] {A : Atlas X} {g : RiemannianMetric A}
    {f : SmoothFunction A}

/-- Rescaling each original tensor and translating the potential preserve the
same exterior manifold and change its threshold by the prescribed constant. -/
def SmoothExterior.rescaleAndShift {N : Type u} [TopologicalSpace N] [ChartedSpace V N]
    [IsManifold model ∞ N] (E : SmoothExterior g f N) {a : ℝ} (ha : 0 < a) (k : ℝ) :
    SmoothExterior (g.rescale a ha) (f.subConstant k) N where
  project := E.project
  full_source := E.full_source
  threshold := E.threshold-k
  target_eq := by
    rw [E.target_eq]
    ext x
    change E.threshold < f x ↔ E.threshold-k < f x-k
    exact (sub_lt_sub_iff_right k).symm
  regular := E.regular
  coordinates := E.coordinates
  metric := scaleMetric a ha E.metric
  potential := E.potential - ContMDiffMap.const k
  potential_project y := by
    change f (E.project y) - k = E.potential y + -k
    rw [E.potential_project,sub_eq_add_neg]
  inner p z hz v w := congrArg (a * ·) (E.inner p z hz v w)

end BryantOrbifold
namespace BryantOrbifold
universe u
variable {X : Type u} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}

/-- The full orbifold end contract from spatial scalar-cylinder limits along
physically escaping regular centers and cofinal transverse necks on the fixed
regular manifold, both before normalization. -/
def SphericalEndInput.ofTransverseNecksAndScalarCylinderCharts
    (hcharts : CylindricalModel g f → HasSubsequentialScalarCylinderCharts g.regularMetric
      (comap (Subtype.val : A.regularOpen → X) (cocompact X)) id)
    (hnecks : CylindricalModel g f → HasCofinalTransverseSphericalNecks f.regularPotential) :
    SphericalEndInput g f := by
  classical
  have hcurv (H : CylindricalModel g f) := H.curvature_and_regularity_of_regular_spatial_charts
    (hcharts H)
  have hraw (H : CylindricalModel g f) :
      (∀ x, 0 < g.scalar x) ∧ Tendsto (f : X → ℝ) (cocompact X) atTop := by
    let : ConnectedSpace X := H.connected
    let : NoncompactSpace X := H.noncompact
    have h := hcurv H
    have hr := raw_and_scalar_leading_of_cylindrical_curvature H.steady h.1 h.2.1 h.2.2.1
    exact ⟨hr.1,hr.2.1⟩
  refine ⟨fun H => ⟨Eventually.of_forall (hraw H).1,(hraw H).2⟩,?_⟩
  intro H p a ha hp he
  apply Classical.choice
  let : ConnectedSpace X := H.connected
  let : NoncompactSpace X := H.noncompact
  let : CompleteSpace X := H.complete
  let : ProperSpace X := properSpace_of_complete_chain_metric H.length
  obtain ⟨hpos,hco⟩ := hraw H
  have hone := H.oneEnd_of_potential_exhaustion hco
  obtain ⟨b,hr⟩ := g.exists_regular_superlevel f ha he (hcurv H).1
  let O := f.regularSuperlevel b
  let : LocallyCompactSpace O := ChartedSpace.locallyCompactSpace V _
  let : SigmaCompactSpace O := inferInstance
  have hn : Nonempty O := by
    obtain ⟨q,hq⟩ := (hco.eventually_gt_atTop b).exists
    exact ⟨⟨⟨q,hr q hq⟩,hq⟩⟩
  have hneck := (hnecks H).restrict_of_superlevel O hn b (fun _ h => h)
  let E := g.superlevelExterior f b hr hn
  let N := E.rescaleAndShift ha (f p)
  obtain ⟨q,d,hd,hq,heq,hs,_,_⟩ := exists_normalized H.steady hpos hco
  have heqa : d = a := (heq p).symm.trans (he p)
  subst d
  have hk : f q = f p := le_antisymm (hq p) (hp q)
  rw [hk] at hs
  have hco' : Tendsto (f.subConstant (f p) : X → ℝ) (cocompact X) atTop :=
    tendsto_atTop_add_const_right _ (-f p) hco
  have hR : Tendsto (g.rescale a ha).scalar (cocompact X) (𝓝 0) := by
    have h := ((hcurv H).1.const_mul a⁻¹)
    rw [mul_zero] at h
    refine h.congr fun x => ?_
    exact (metricScalarAt_scaleMetric a ha (g.lift x) (A.chart x).origin).symm
  obtain ⟨T,hT⟩ := eventually_atTop.mp (N.eventually_normalEndChart_of_transverse_neck
    hs hco' hR hone)
  obtain ⟨c,hc,Φ,l,r,hlr,hdom,haxis,hends⟩ := hneck.sub_const (f p) T
  obtain ⟨C,_,_⟩ := hT c hc Φ hlr hdom haxis hends
  let L := comap (norm : V → ℝ) atTop
  let J (z : O) : A.regularOpen := z.val
  let j (z : V) : X := (J (C.chart z)).val
  have hphys : Tendsto j L (cocompact X) := by
    apply hasBasis_cocompact.tendsto_right_iff.mpr
    intro K hK
    obtain ⟨D,hD⟩ := (hK.image (f.subConstant (f p)).continuous).bddAbove
    filter_upwards [tendsto_comap.eventually_gt_atTop (max D C.start)] with z hz
    intro hk
    have h := hD (mem_image_of_mem _ hk)
    change (f.subConstant (f p)) (N.project (C.chart z)) ≤ D at h
    rw [N.potential_project,C.potential_eq z ((C.source_iff z).mpr
      ((le_max_right ..).trans_lt hz))] at h
    exact (not_lt.mpr h) ((le_max_left ..).trans_lt hz)
  have hJ : Tendsto (J ∘ C.chart) L
      (comap (Subtype.val : A.regularOpen → X) (cocompact X)) := tendsto_comap_iff.mpr hphys
  let G := scaleMetric a ha g.regularMetric
  have hpull : localPullMetric G J (isLocalDiffeomorph_subtype_val O) = N.metric := by
    rw [show localPullMetric G J _ = G.restrictOpen O from localPullMetric_subtype_val G O]
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rfl
  have hRC : Tendsto (fun z => metricScalarAt N.metric (C.chart z)) L (𝓝 0) :=
    (hR.comp hphys).congr fun z => N.scalar_project (C.chart z)
  obtain ⟨hjets,hΔ,hRic⟩ := C.ambient_estimates_of_local_isometry_cylinder_charts
    (N.soliton hs) G J (isLocalDiffeomorph_subtype_val O) hpull hRC
    (((hcharts H).rescale ha).comp hJ)
  exact ⟨N.sphericalEndOfCylindricalCurvature C hs hco' hjets hΔ hRic⟩

end BryantOrbifold
