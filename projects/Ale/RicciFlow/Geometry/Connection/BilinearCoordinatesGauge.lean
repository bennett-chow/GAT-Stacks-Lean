/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.BilinearCoordinatesNorm
import RicciFlow.Geometry.Connection.GaugeCoordinates
import RicciFlow.Geometry.Hodge.FrameTensorGauge

/-! # The actual mean coefficient increment under geometric gauge transport

Full tensor transport leaves actual coframe coefficients unchanged. The genuine
new mean therefore differs from the old mean by at most the actual residual
against the transported old mean, with constant one in operator norm.
-/

noncomputable section
open Bundle ContinuousLinearMap
open scoped Manifold ContDiff
namespace DifferentialGeometry
open DifferentialForm Geometry.Hodge.Frame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : SmoothRiemannianMetric I M)
  (X Y : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
  (φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
  (hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))))
  (hY : ∀ i x, Y i x = (φ x).symm (X i x))
  (hYframe : IsLocalFrameOn I E ∞ (fun i x => Y i x) Set.univ)
  (hYorth : ∀ x i j, (g.gaugeMetric φ hφ).inner x (Y i x) (Y j x) =
    if i = j then 1 else 0)

include hY in
/-- Full actual tensor transport preserves the fixed Euclidean coefficient
map in the actual inverse frame and pulled-back metric. -/
theorem metricFrameBilinearCoordinates_gauge
    (T : Cₛ^∞⟮I; E →L[ℝ] E →L[ℝ] E,
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)⟯)
    (x : M) :
    metricFrameBilinearCoordinates (g.gaugeMetric φ hφ) Y hYframe hYorth x
      (T.gaugeBilinear φ hφ x) =
    metricFrameBilinearCoordinates g X hframe horth x (T x) := by
  let q := metricFrameCoordinates g X hframe horth x
  let q' := metricFrameCoordinates (g.gaugeMetric φ hφ) Y hYframe hYorth x
  have hq (v : TangentSpace I x) : q' v = q (φ x v) := by
    simpa only [metricFrameGauge_apply, ContinuousLinearEquiv.symm_apply_apply] using
      metricFrameCoordinates_gauge g X hframe horth φ hφ Y hY hYframe hYorth x v
  have hi (a : EuclideanSpace ℝ ι) : (φ x) (q'.symm a) = q.symm a := by
    apply q.injective
    rw [← hq, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  change q' ((φ x).symm (T x (φ x (q'.symm a)) (φ x (q'.symm b)))) =
    q (T x (q.symm a) (q.symm b))
  rw [hq, ContinuousLinearEquiv.apply_symm_apply, hi, hi]

variable [CompactSpace M]

include hY in
/-- The increment of the genuine mean coefficient map is bounded by the
actual residual against the transported old mean. The scalar projections,
mean preservation and change of all three coordinate slots are derived. -/
theorem norm_meanCoordinates_sub_le_gauge_residual
    (α α' : ι → DifferentialForm I M 2) {t : ℝ}
    (ht : ∀ x, orderedBilinearNorm ((g.gaugeMetric φ hφ).inner x) (fun i => Y i x)
      (frameTensor Y α' x -
        (frameTensorMeanProjection g X hframe horth α).gaugeBilinear φ hφ x) ≤ t)
    (b : M) :
    ‖metricFrameBilinearCoordinates (g.gaugeMetric φ hφ) Y hYframe hYorth b
        (frameTensorMeanProjection (g.gaugeMetric φ hφ) Y hYframe hYorth α' b) -
      metricFrameBilinearCoordinates g X hframe horth b
        (frameTensorMeanProjection g X hframe horth α b)‖ ≤ t := by
  let g' := g.gaugeMetric φ hφ
  let β := fun k => fiberwisePullback
    (frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (α k)))
    ⟨fun x => (φ x).toContinuousLinearMap, hφ⟩
  have hb : frameTensor Y β = (frameTensorMeanProjection g X hframe horth α
      ).gaugeBilinear φ hφ :=
    frameTensor_fiberwisePullback_inverseFrame X Y φ hφ hY _
  have hp : frameTensorMeanProjection g' Y hYframe hYorth β =
      (frameTensorMeanProjection g X hframe horth α).gaugeBilinear φ hφ :=
    frameTensorMeanProjection_gauge_mean X Y φ hφ hY g hframe horth hYframe hYorth α
  have hbound := orderedBilinearNorm_frameTensorMeanProjection_le
    g' Y hYframe hYorth (α' - β) (fun x => by
      simpa only [frameTensor_sub, ContMDiffSection.coe_sub, Pi.sub_apply, hb] using ht x) b
  have hnorm := norm_metricFrameBilinearCoordinates_le_orderedBilinearNorm
    g' Y hYframe hYorth b (frameTensorMeanProjection g' Y hYframe hYorth (α' - β) b)
  have h := hnorm.trans hbound
  rw [frameTensorMeanProjection_sub, hp] at h
  have he (A B : TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] TangentSpace I b) :
      metricFrameBilinearCoordinates g' Y hYframe hYorth b (A - B) =
        metricFrameBilinearCoordinates g' Y hYframe hYorth b A -
          metricFrameBilinearCoordinates g' Y hYframe hYorth b B := by
    exact ((metricFrameCoordinates g' Y hYframe hYorth b).arrowCongr
      ((metricFrameCoordinates g' Y hYframe hYorth b).arrowCongr
        (metricFrameCoordinates g' Y hYframe hYorth b))).map_sub A B
  simp only [ContMDiffSection.coe_sub, Pi.sub_apply, he] at h
  rw [metricFrameBilinearCoordinates_gauge g X Y hframe horth φ hφ hY hYframe hYorth] at h
  simpa only [g'] using h

end DifferentialGeometry
