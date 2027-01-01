/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Volume
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.BallImage
import DifferentialGeometry.Geometry.Collapse.CurvatureRadiusPullback
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SmoothBallVolumeContinuity
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.ForwardApproximation
import DifferentialGeometry.Geometry.Metric.Pullback.Local
import DifferentialGeometry.Topology.Manifold.OpenSubtype
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.NoncollapseLocalization

import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.Curvature
import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.RiemannianDistance

/-! # Volume at a marked point of a smooth limit

A positive-radius ball in the smooth limit supplies actual volume inside late
metric balls. The comparison embeddings may be defined only on an exhaustion.
-/

noncomputable section

open Filter Set MeasureTheory
open scoped Manifold Topology ENNReal NNReal

namespace DifferentialGeometry.CheegerGromovCompactness

open Integral.Measure

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

private local instance (P : PointedRiemannianManifold.{u, v, w} I) : MeasurableSpace P.M :=
  borel P.M
private local instance (P : PointedRiemannianManifold.{u, v, w} I) : BorelSpace P.M := ⟨rfl⟩

/-- Riemannian volume of the open intrinsic ball centered at the marked point. -/
def PointedRiemannianManifold.markedBallVolume (P : PointedRiemannianManifold.{u, v, w} I)
    (r : ℝ) : ℝ≥0∞ :=
  riemannianVolumeMeasure I P.M P.metric (riemannianBallOf P.metric P.basepoint r)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- Positive-radius balls have positive Riemannian volume. -/
theorem PointedRiemannianManifold.markedBallVolume_pos
    (P : PointedRiemannianManifold.{u, v, w} I) {r : ℝ} (hr : 0 < r) :
    0 < P.markedBallVolume r := by
  let := riemannianVolumeMeasure_isOpenPosMeasure P.metric
  apply (isOpen_riemannianBallOf P.metric P.basepoint r).measure_pos
    (riemannianVolumeMeasure I P.M P.metric)
  refine ⟨P.basepoint, ?_⟩
  change riemannianEDistOf P.metric _ _ < _
  simpa only [riemannianEDistOf_self, ENNReal.ofReal_pos] using hr

omit [CompleteSpace E] in
/-- Completeness puts a marked ball inside a compact set of finite volume. -/
theorem PointedRiemannianManifold.markedBallVolume_lt_top
    (P : PointedRiemannianManifold.{u, v, w} I) (hc : MetricComplete P) (r : ℝ) :
    P.markedBallVolume r < ⊤ := by
  let μ := riemannianVolumeMeasure I P.M P.metric
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts P.metric
  have complete : RiemannianMetricComplete P.metric := ⟨MetricComplete.complete P hc⟩
  have hK := complete.closedEBall_isCompact P.basepoint r
  refine lt_of_le_of_lt (measure_mono (μ := μ) ?_) (hK.measure_lt_top (μ := μ))
  intro x hx
  exact le_of_lt (show riemannianEDistOf P.metric P.basepoint x < ENNReal.ofReal r from hx)

variable {X : PointedRiemannianSeq.{u, v, w} (I := I)}
  {L : PointedRiemannianManifold.{u, v, w} I} {φ : ℕ → ℕ}

omit [NeZero (Module.finrank ℝ E)] in
/-- A compact set in the limiting metric has the limit of the volumes of its
images under the comparison maps, with no regularity condition on its boundary. -/
theorem PointedRiemannianConvergenceMaps.tendsto_volume_image_compact
    (F : PointedRiemannianConvergenceMaps X L φ) (C : MetricConvergenceData F)
    (hC : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    {K : Set L.M} (hK : IsCompact K) :
    Tendsto (fun i => riemannianVolumeMeasure I (X.obj (φ i)).M (X.obj (φ i)).metric
        (F.map i '' K)) atTop (𝓝 (riemannianVolumeMeasure I L.M L.metric K)) := by
  have h := F.tendsto_setLIntegral_image C hC hK (fun _ _ => (1 : ℝ≥0∞))
    (fun _ => measurable_const) (B := 1) (f := fun _ => 1) ENNReal.one_ne_top
    (Eventually.of_forall fun _ _ _ => le_rfl) (fun _ _ => tendsto_const_nhds)
  simpa only [setLIntegral_one] using h

private theorem exists_dilation {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ d : ℝ, 1 < d ∧ d * a < b := by
  refine ⟨(a + b) / (2 * a), (lt_div_iff₀ (by positivity)).mpr (by linarith), ?_⟩
  field_simp
  nlinarith [mul_pos ha (sub_pos.mpr hab)]

/-- The image of the closed inner ball eventually lies in the open outer ball
of the varying manifolds, with center at the marked point. -/
theorem PointedRiemannianConvergenceMaps.eventually_inner_ball_image_subset
    (F : PointedRiemannianConvergenceMaps X L φ) (C : MetricConvergenceData F)
    (hC : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hcomplete : MetricComplete L) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ i in atTop, F.map i '' riemannianClosedBallOf L.metric L.basepoint a ⊆
      riemannianBallOf (X.obj (φ i)).metric (X.obj (φ i)).basepoint b := by
  obtain ⟨dilation, hDilation, hscale⟩ := exists_dilation ha hab
  have hcenter : L.basepoint ∈ riemannianClosedBallOf L.metric L.basepoint a := by
    change riemannianEDistOf L.metric _ _ ≤ _
    rw [riemannianEDistOf_self]
    exact bot_le
  filter_upwards [F.eventually_edist_map_le_on_closed_ball C (fun i => by rw [hC i]; rfl)
    hcomplete L.basepoint ha.le hDilation] with i hi
  rintro _ ⟨x, hx, rfl⟩
  change riemannianEDistOf _ _ _ < ENNReal.ofReal b
  rw [← F.basepoint_map i]
  exact (hi.2 _ hcenter _ hx).trans_lt <| lt_of_le_of_lt
    ((mul_le_mul' le_rfl hx).trans_eq (ENNReal.ofReal_mul (by linarith : 0 ≤ dilation)).symm)
    ((ENNReal.ofReal_lt_ofReal_iff (ha.trans hab)).2 hscale)

/-- Positive mass is already visible on a compact ball strictly inside any given radius. -/
theorem PointedRiemannianConvergenceMaps.eventually_marked_ball_volume_pos_uniform
    (F : PointedRiemannianConvergenceMaps X L φ) (C : MetricConvergenceData F)
    (hC : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hcomplete : MetricComplete L) {b : ℝ} (hb : 0 < b) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ᶠ i in atTop, (c : ℝ≥0∞) < (X.obj (φ i)).markedBallVolume b := by
  let a := b / 2
  have ha : 0 < a := half_pos hb
  let K := riemannianClosedBallOf L.metric L.basepoint a
  let μ := riemannianVolumeMeasure I L.M L.metric
  have hc : RiemannianMetricComplete L.metric := ⟨MetricComplete.complete L hcomplete⟩
  have hK : IsCompact K := hc.closedEBall_isCompact L.basepoint a
  have hμ : μ K > 0 := by
    have inner := L.markedBallVolume_pos ha
    have sub : riemannianBallOf L.metric L.basepoint a ⊆ K := by
      intro y hy
      exact le_of_lt (show riemannianEDistOf L.metric L.basepoint y < ENNReal.ofReal a from hy)
    exact inner.trans_le (measure_mono sub)
  obtain ⟨c, hc0, hcK⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hμ
  refine ⟨c, by exact_mod_cast hc0, ?_⟩
  have himage := F.tendsto_volume_image_compact C hC hK
  filter_upwards [himage.eventually_const_lt hcK,
    F.eventually_inner_ball_image_subset C hC hcomplete ha (half_lt_self hb)] with i hi hsub
  exact hi.trans_le (measure_mono hsub)


/-- A single threshold works for every sequence of marked radii in a fixed
positive, bounded interval. The exponent three is the volume normalization
used for the thick-thin decomposition of a three-dimensional flow. -/
theorem PointedRiemannianConvergenceMaps.eventually_thick_at_bounded_radii
    (F : PointedRiemannianConvergenceMaps X L φ) (C : MetricConvergenceData F)
    (hC : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hcomplete : MetricComplete L) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ w : ℝ, 0 < w ∧ ∀ᶠ i in atTop, ∀ r ∈ Icc a b,
      ENNReal.ofReal (w * r ^ 3) < (X.obj (φ i)).markedBallVolume r := by
  obtain ⟨c, hc, hmass⟩ := F.eventually_marked_ball_volume_pos_uniform C hC hcomplete ha
  have hb := ha.trans_le hab
  have hw : 0 < (c : ℝ) / b ^ 3 := div_pos (by exact_mod_cast hc) (pow_pos hb 3)
  refine ⟨(c : ℝ) / b ^ 3, hw, ?_⟩
  filter_upwards [hmass] with i hi
  intro r hr
  have hvol : (X.obj (φ i)).markedBallVolume a ≤ (X.obj (φ i)).markedBallVolume r :=
    measure_mono (riemannianBallOf_mono (X.obj (φ i)).metric
    (X.obj (φ i)).basepoint hr.1)
  have hbound : (c : ℝ) / b ^ 3 * r ^ 3 ≤ c := by
    calc _ ≤ (c : ℝ) / b ^ 3 * b ^ 3 :=
           mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha.le.trans hr.1) hr.2 _) hw.le
         _ = _ := div_mul_cancel₀ _ (pow_ne_zero _ hb.ne')
  exact (ENNReal.ofReal_le_ofReal hbound).trans_lt <| by
    simpa only [ENNReal.ofReal_coe_nnreal] using hi.trans_le hvol

/-- If the radii converge to a positive number, one threshold works eventually. -/
theorem PointedRiemannianConvergenceMaps.eventually_thick_at_converging_radii
    (F : PointedRiemannianConvergenceMaps X L φ) (C : MetricConvergenceData F)
    (hC : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hcomplete : MetricComplete L) {r : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (hr : Tendsto r atTop (𝓝 R)) :
    ∃ w : ℝ, 0 < w ∧ ∀ᶠ i in atTop,
      ENNReal.ofReal (w * (r i) ^ 3) < (X.obj (φ i)).markedBallVolume (r i) := by
  obtain ⟨w, hw, hvolume⟩ := F.eventually_thick_at_bounded_radii C hC hcomplete
    (half_pos hR) (show R / 2 ≤ R + 1 by linarith)
  refine ⟨w, hw, ?_⟩
  filter_upwards [hvolume, hr.eventually_const_lt (half_lt_self hR),
    hr.eventually_lt_const (lt_add_one R)] with i hi hlo hhi
  exact hi _ ⟨hlo.le, hhi.le⟩


end DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.CheegerGromovCompactness

open Integral.Measure
open Bundle

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : PointedRiemannianSeq.{u, v, w} (I := I)}
  {L : PointedRiemannianManifold.{u, v, w} I} {φ : ℕ → ℕ}

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

private local instance (P : PointedRiemannianManifold.{u, v, w} I) : MeasurableSpace P.M :=
  borel P.M
private local instance (P : PointedRiemannianManifold.{u, v, w} I) : BorelSpace P.M := ⟨rfl⟩

omit [CompleteSpace E] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Positive-radius distance spheres have zero volume. The underlying continuity
theorem integrates the exponential Jacobian up to the cut distance in each direction. -/
private theorem volume_at_radius
    (P : PointedRiemannianManifold.{u, v, w} I) [ConnectedSpace P.M]
    (hc : MetricComplete P) {R : ℝ} (hR : 0 < R) :
    ContinuousAt P.markedBallVolume R ∧
      riemannianVolumeMeasure I P.M P.metric (riemannianClosedBallOf P.metric P.basepoint R) =
        P.markedBallVolume R := by
  have complete : RiemannianMetricComplete P.metric := ⟨MetricComplete.complete P hc⟩
  let : TopologicalSpace.MetrizableSpace P.M := _root_.Manifold.metrizableSpace I P.M
  let : T3Space P.M := inferInstance
  let : RiemannianBundle (fun x : P.M => TangentSpace I x) := ⟨P.metric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : P.M => TangentSpace I x) :=
    ⟨⟨P.metric.inner, P.metric.contMDiff.continuous, by intros; rfl⟩⟩
  let : EMetricSpace P.M := EMetricSpace.ofRiemannianMetric I P.M
  let : IsRiemannianManifold I P.M := ⟨fun _ _ => rfl⟩
  let : CompleteSpace P.M := complete.complete
  have compat : Geometry.Riemannian.IsMetricNorm (I := I) P.metric :=
    fun x v => Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) P.metric x v
  have cont : ContinuousAt P.markedBallVolume R :=
    PDE.RicciFlow.Perelman.KappaSolutions.smooth_segBall_vol_cont P.metric compat P.basepoint hR
  refine ⟨cont, le_antisymm ?_ ?_⟩
  · have hright := cont.continuousWithinAt (s := Ioi R)
    apply ge_of_tendsto hright
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply measure_mono
    intro y hy
    exact lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff (hR.trans ht)).mpr ht)
  · apply measure_mono
    intro y hy
    exact le_of_lt (show riemannianEDistOf P.metric P.basepoint y < ENNReal.ofReal R from hy)

/-- Ball volumes converge even if the radii vary, provided that the limiting radius
is positive. Completeness and connectedness yield continuity in the limit radius. -/
theorem PointedRiemannianConvergenceMaps.tendsto_marked_ball_volume
    [ConnectedSpace L.M] (F : PointedRiemannianConvergenceMaps X L φ)
    (C : MetricConvergenceData F)
    (hC : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hcomplete : MetricComplete L) {r : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (hr : Tendsto r atTop (𝓝 R)) :
    Tendsto (fun i => (X.obj (φ i)).markedBallVolume (r i)) atTop
      (𝓝 (L.markedBallVolume R)) := by
  have hc : RiemannianMetricComplete L.metric := ⟨MetricComplete.complete L hcomplete⟩
  have hcont : ContinuousAt L.markedBallVolume R :=
    (volume_at_radius L hcomplete hR).1
  have hclosed (s : ℝ) (hs : 0 < s) :
      riemannianVolumeMeasure I L.M L.metric (riemannianClosedBallOf L.metric L.basepoint s) =
        L.markedBallVolume s := (volume_at_radius L hcomplete hs).2
  have him (s : ℝ) (hs : 0 < s) := (hclosed s hs) ▸
    F.tendsto_volume_image_compact C hC (hc.closedEBall_isCompact L.basepoint s)
  apply tendsto_order.mpr
  constructor
  · intro lo hlo
    have hleft : Tendsto (fun x : ℝ => x) (𝓝[<] R) (𝓝 R) := tendsto_id.mono_left inf_le_left
    have he : ∀ᶠ s in 𝓝[<] R, s < R ∧ 0 < s ∧ lo < L.markedBallVolume s := by
      filter_upwards [self_mem_nhdsWithin, hleft.eventually_const_lt hR,
        (hcont.tendsto.comp hleft).eventually_const_lt hlo] with s hs hs0 hv
      exact ⟨hs, hs0, hv⟩
    obtain ⟨s, hsR, hs0, hslo⟩ := he.exists
    obtain ⟨a, hsa, haR⟩ := exists_between hsR
    filter_upwards [(him s hs0).eventually_const_lt hslo,
      F.eventually_inner_ball_image_subset C hC hcomplete hs0 hsa,
      hr.eventually_const_lt haR] with i hi himage har
    exact hi.trans_le (measure_mono (himage.trans (riemannianBallOf_mono _ _ har.le)))
  · intro hi hhi
    have hright : Tendsto (fun x : ℝ => x) (𝓝[>] R) (𝓝 R) := tendsto_id.mono_left inf_le_left
    have he : ∀ᶠ s in 𝓝[>] R, R < s ∧ L.markedBallVolume s < hi := by
      filter_upwards [self_mem_nhdsWithin,
        (hcont.tendsto.comp hright).eventually_lt_const hhi] with s hs hv
      exact ⟨hs, hv⟩
    obtain ⟨s, hRs, hshi⟩ := he.exists
    obtain ⟨b, hRb, hbs⟩ := exists_between hRs
    obtain ⟨d, hd, hmargin⟩ := exists_dilation (hR.trans hRb) hbs
    filter_upwards [(him s (hR.trans hRs)).eventually_lt_const hshi,
      F.eventually_ball_subset_image_closed_ball C (fun i => by rw [hC i]; rfl)
        hcomplete L.basepoint hd hmargin, hr.eventually_lt_const hRb] with i hv hsub hrb
    have hmark : F.map i L.basepoint = (X.obj (φ i)).basepoint := F.basepoint_map i
    rw [hmark] at hsub
    exact lt_of_le_of_lt (measure_mono ((riemannianBallOf_mono _ _ hrb.le).trans hsub.2)) hv


/-- In a three-dimensional time-normalized hyperbolic core the curvature
radius tends to two. Along any such sequence of radii the actual ratios tend
to the strictly positive volume of the limit ball of radius two divided by eight. -/
theorem PointedRiemannianConvergenceMaps.radius_two_volume_ratio
    [ConnectedSpace L.M] (F : PointedRiemannianConvergenceMaps X L φ)
    (C : MetricConvergenceData F)
    (hC : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hcomplete : MetricComplete L) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 2)) :
    0 < (L.markedBallVolume 2).toReal / 8 ∧
      Tendsto (fun i => ((X.obj (φ i)).markedBallVolume (r i)).toReal / (r i) ^ 3)
        atTop (𝓝 ((L.markedBallVolume 2).toReal / 8)) := by
  have hf := (L.markedBallVolume_lt_top hcomplete 2).ne
  have hv := (ENNReal.tendsto_toReal hf).comp
    (F.tendsto_marked_ball_volume C hC hcomplete (by norm_num) hr)
  refine ⟨div_pos (ENNReal.toReal_pos (L.markedBallVolume_pos (by norm_num)).ne' hf)
    (by norm_num), ?_⟩
  convert hv.div (hr.pow 3) (by norm_num : (2 : ℝ) ^ 3 ≠ 0) using 1 <;>
    norm_num [Pi.div_def, Function.comp_def]

end DifferentialGeometry.CheegerGromovCompactness

/-! # Comparing jets on the source of a hyperbolic core chart

The canonical smooth convergence record measures derivatives of the metric
pullback between open sets. Estimates for sectional curvature use the same
map viewed as a local diffeomorphism into the whole time slice.
-/

noncomputable section

open Filter Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.CheegerGromovCompactness

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : PointedRiemannianSeq.{u, v, w} (I := I)}
  {L : PointedRiemannianManifold.{u, v, w} I} {φ : ℕ → ℕ}

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- Smooth pointed convergence controls the derivatives of the pullback
metric of the actual varying manifold, uniformly on each compact subset. -/
theorem PointedRiemannianConvergenceMaps.eventually_local_pullback_derivatives
    (F : PointedRiemannianConvergenceMaps X L φ) (C : MetricConvergenceData F)
    (hC : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    {K : Set L.M} (hK : IsCompact K) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop,
      let U := metricSourceOpenSubset F i
      let e := F.partialDiffeomorph i
      let he := isLocalDiffeomorph_restrict_open (I := I) (J := I) U
        (fun z => e.isLocalDiffeomorphAt I I ∞ z.property)
      K ⊆ F.source i ∧ ∀ x : U, (x : L.M) ∈ K → ∀ k ≤ m,
        metricDerivNorm k (localPullMetric (X.obj (φ i)).metric (fun y : U => e y) he)
          (L.metric.restrictOpen U) (L.metric.restrictOpen U) x ≤ δ := by
  obtain ⟨N, hN⟩ := C.converges K hK m δ hδ
  filter_upwards [eventually_ge_atTop N] with i hi
  obtain ⟨hsource, hbound⟩ := hN i hi
  rw [hC i] at hbound
  let U := metricSourceOpenSubset F i
  let e := F.partialDiffeomorph i
  let he := isLocalDiffeomorph_restrict_open (I := I) (J := I) U
    (fun z => e.isLocalDiffeomorphAt I I ∞ z.property)
  let G : SmoothRiemannianMetric I U := Diffeomorph.pullbackMetric
    ((X.obj (φ i)).metric.restrictOpen (metricTargetOpenSubset F i))
    (metricSourceTargetDiffeomorph F i)
  have heq : localPullMetric (X.obj (φ i)).metric (fun y : U => e y) he =
      G := by
    ext x v w
    rw [localPullMetric_inner, mfderiv_restrict_open]
    change _ = (Diffeomorph.pullbackMetric
      ((X.obj (φ i)).metric.restrictOpen (metricTargetOpenSubset F i))
      (metricSourceTargetDiffeomorph F i)).inner x v w
    erw [Diffeomorph.pullbackMetric_inner]
    change _ = (X.obj (φ i)).metric.inner _ _ _
    erw [metric_source_target_diffeomorph_mfderiv, metric_source_target_diffeomorph_mfderiv]
    rfl
  let _ : IsManifold I ∞ U := metric_source_domain_smooth F i
  let _ : SigmaCompactSpace U := metric_source_domain_sigma_compact F i (F.isSigmaCompact_source i)
  have hcompact : IsCompact (metricSourceCompactSet F i K : Set U) :=
    metric_source_compact_set_is_compact F i hK hsource
  change metricDerivNormSupOn (metricSourceCompactSet F i K) m G
    (L.metric.restrictOpen U) (L.metric.restrictOpen U) < δ at hbound
  refine ⟨hsource, ?_⟩
  intro x hx k hk
  change metricDerivNorm k (localPullMetric (X.obj (φ i)).metric (fun y : U => e y) he)
    (L.metric.restrictOpen U) (L.metric.restrictOpen U) x ≤ δ
  rw [heq]
  exact (derivNorm_le_sup (I := I) (M := U) hcompact hk G
    (L.metric.restrictOpen U) (L.metric.restrictOpen U)
    (show x ∈ metricSourceCompactSet F i K from hx)).trans hbound.le

end DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.CheegerGromovCompactness

open Geometry.Curvature Geometry.Riemannian Geometry.Collapse
open scoped ENNReal

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : PointedRiemannianSeq.{u, v, w} (I := I)}
  {L : PointedRiemannianManifold.{u, v, w} I} {φ : ℕ → ℕ}

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- The curvature radii at the marks tend to two under smooth pointed convergence
to a complete manifold of constant sectional curvature minus one quarter.
The radii here are defined by lower sectional bounds on actual metric balls. -/
theorem PointedRiemannianConvergenceMaps.tendsto_hyperbolic_core_radius
    (F : PointedRiemannianConvergenceMaps X L φ) (C : MetricConvergenceData F)
    (hC : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hdim : 2 ≤ Module.finrank ℝ E) (hcomplete : MetricComplete L)
    (hsec : ∀ p : L.M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
      sectionalCurvature L.metric p v w = -(1 / 4 : ℝ)) :
    let R := fun i => curvatureRadius (X.obj (φ i)).metric (X.obj (φ i)).basepoint
    (∀ᶠ i in atTop, R i ≠ ⊤) ∧ Tendsto (fun i => (R i).toReal) atTop (𝓝 2) := by
  let K := riemannianClosedBallOf L.metric L.basepoint 4
  have hc : RiemannianMetricComplete L.metric := ⟨MetricComplete.complete L hcomplete⟩
  have hK : IsCompact K := hc.closedEBall_isCompact L.basepoint 4
  have capture := F.eventually_ball_subset_image_closed_ball C (fun i => by rw [hC i]; rfl)
    hcomplete L.basepoint (by norm_num : 1 < (3 / 2 : ℝ)) (by norm_num : 3 / 2 * (2 : ℝ) < 4)
  have hunit : 1 / Real.sqrt (1 / 4 : ℝ) = 2 := by norm_num [Real.sqrt_div]
  let R := fun i => curvatureRadius (X.obj (φ i)).metric (X.obj (φ i)).basepoint
  have hclose (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop, R i ≠ ⊤ ∧ |(R i).toReal - 2| < ε := by
    obtain ⟨δ, hδ, hnear⟩ := exists_pos_curvatureRadius_close_of_pullback_metricDerivNorm_le
      (show (0 : ℝ) < 1 / 4 by norm_num) hε
    filter_upwards [capture, F.eventually_local_pullback_derivatives C hC hK 2 hδ] with i hcap hjets
    let U := metricSourceOpenSubset F i
    let e := F.partialDiffeomorph i
    let D : Set U := (Subtype.val : U → L.M) ⁻¹' K
    let p : U := ⟨L.basepoint, F.base_mem i⟩
    have hU : (U : Set L.M) ⊆ e.source := Subset.rfl
    have hloc : riemannianBallOf (X.obj (φ i)).metric (e p) (1 / Real.sqrt (1 / 4 : ℝ)) ⊆
        (fun x : U => e x) '' D := by
      rw [hunit]
      intro y hy
      obtain ⟨z, hz, hez⟩ := hcap.2 hy
      exact ⟨⟨z, hjets.1 hz⟩, hz, hez⟩
    have h := hnear E H I L.M E H I (X.obj (φ i)).M e U hU L.metric (X.obj (φ i)).metric
      D p hdim hloc (fun x hx k hk => hjets.2 x hx k hk)
      (fun x _ v w hw => hsec x v w hw)
    have hmark : e p = (X.obj (φ i)).basepoint := F.basepoint_map i
    simpa only [hmark, hunit] using h
  refine ⟨(hclose 1 zero_lt_one).mono (fun _ => And.left), ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hclose ε hε] with i hi
  simpa only [Real.dist_eq] using hi.2

end DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.CheegerGromovCompactness

open Geometry.Curvature Geometry.Riemannian Geometry.Collapse
open scoped ENNReal

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : PointedRiemannianSeq.{u, v, w} (I := I)}
  {L : PointedRiemannianManifold.{u, v, w} I} {φ : ℕ → ℕ}

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

/-- At a fixed marked point of a complete hyperbolic limit, the true lower curvature
radii converge to two and the normalized ball volumes converge to a positive number.
All radii and volumes in this assertion are measured in the converging metrics. -/
theorem PointedRiemannianConvergenceMaps.hyperbolic_core_volume_ratio
    [ConnectedSpace L.M] (F : PointedRiemannianConvergenceMaps X L φ)
    (C : MetricConvergenceData F)
    (hC : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hdim : Module.finrank ℝ E = 3) (hcomplete : MetricComplete L)
    (hsec : ∀ p : L.M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
      sectionalCurvature L.metric p v w = -(1 / 4 : ℝ)) :
    let ρ := fun i => curvatureRadius (X.obj (φ i)).metric (X.obj (φ i)).basepoint
    let V := (L.markedBallVolume 2).toReal / 8
    (∀ᶠ i in atTop, ρ i ≠ ⊤) ∧ Tendsto (fun i => (ρ i).toReal) atTop (𝓝 2) ∧ 0 < V ∧
      Tendsto (fun i => ((X.obj (φ i)).markedBallVolume (ρ i).toReal).toReal /
        (ρ i).toReal ^ 3) atTop (𝓝 V) ∧
      ∃ w : ℝ, 0 < w ∧ ∀ᶠ i in atTop,
        ENNReal.ofReal (w * (ρ i).toReal ^ 3) < (X.obj (φ i)).markedBallVolume (ρ i).toReal := by
  obtain ⟨hfinite, hr⟩ := F.tendsto_hyperbolic_core_radius C hC (by omega) hcomplete hsec
  obtain ⟨hpos, hratio⟩ := F.radius_two_volume_ratio C hC hcomplete hr
  exact ⟨hfinite, hr, hpos, hratio,
    F.eventually_thick_at_converging_radii C hC hcomplete (by norm_num) hr⟩

end DifferentialGeometry.CheegerGromovCompactness

noncomputable section
open Filter Set
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.CheegerGromovCompactness

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [NeZero (Module.finrank ℝ E)] {H : Type w} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

private def stationary (P : PointedRiemannianManifold.{u, v, w} I) :
    PointedRiemannianSeq.{u, v, w} I := ⟨fun _ => P⟩

private def identityCharts (P : PointedRiemannianManifold.{u, v, w} I) :
    PointedRiemannianConvergenceMaps (stationary P) P id where
  partialDiffeomorph _ := PartialDiffeomorph.refl P.M
  source_exhausts := ⟨fun _ => isOpen_univ, fun _ => Subset.rfl,
    fun K _ => ⟨0, fun _ _ => subset_univ K⟩⟩
  base_mem _ := mem_univ _
  basepoint_map _ := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
set_option maxHeartbeats 1000000 in
private theorem identityCharts_converge (P : PointedRiemannianManifold.{u, v, w} I) :
    ∃ C : MetricConvergenceData (identityCharts P),
      ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData (identityCharts P) i := by
  suffices h : ∀ K : Set P.M, IsCompact K → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ i ≥ N, (CanonicalMetricCompactness.canonicalSourceData (identityCharts P) i).derivNormSupOn
        K m < ε by
    obtain ⟨C, hC, _⟩ := exists_metricConvergenceData_canonicalSourceData (identityCharts P) h
    exact ⟨C, hC⟩
  intro K hK m ε hε
  refine ⟨0, fun i _ => ?_⟩
  let F := identityCharts P
  let U := metricSourceOpenSubset F i
  let _ : IsManifold I ∞ U := metric_source_domain_smooth F i
  let _ : SigmaCompactSpace U := metric_source_domain_sigma_compact F i (F.isSigmaCompact_source i)
  let G : SmoothRiemannianMetric I U := Diffeomorph.pullbackMetric
    (((stationary P).obj (id i)).metric.restrictOpen (metricTargetOpenSubset F i)) (metricSourceTargetDiffeomorph F i)
  have heq : G = P.metric.restrictOpen U := by
    ext x v w
    dsimp only [G]
    erw [Diffeomorph.pullbackMetric_inner]
    change P.metric.inner _ _ _ = P.metric.inner _ _ _
    erw [metric_source_target_diffeomorph_mfderiv, metric_source_target_diffeomorph_mfderiv]
    change P.metric.inner _ (mfderiv I I id (x : P.M) v) (mfderiv I I id (x : P.M) w) = _
    rw [mfderiv_id]
    rfl
  change metricDerivNormSupOn (metricSourceCompactSet F i K) m G
    (P.metric.restrictOpen U) (P.metric.restrictOpen U) < ε
  rw [heq, metricDerivNormSupOn_self]
  exact hε

private abbrev LinearModel := EuclideanSpace ℝ (Fin 3)

/-- The marked simply connected model in the time-one normalization. -/
def hyperboloidMark : PointedRiemannianManifold (𝓡 3) where
  M := Hyperboloid LinearModel
  basepoint := Hyperboloid.origin
  metric := scaleMetric 4 (by norm_num) Hyperboloid.riemannianMetric

/-- The unit hyperboloid with its metric multiplied by four really has cutoff two.
This test passes the constant sequence through the full comparison-chart theorem. -/
theorem scaled_hyperboloid_calibration :
    Geometry.Collapse.curvatureRadius hyperboloidMark.metric hyperboloidMark.basepoint =
      ENNReal.ofReal 2 ∧ 0 < (hyperboloidMark.markedBallVolume 2).toReal / 8 := by
  let P := hyperboloidMark
  let _ : ConnectedSpace P.M := (Hyperboloid.spaceHomeomorph (E := LinearModel)).connectedSpace_iff.mpr inferInstance
  obtain ⟨C, hC⟩ := identityCharts_converge P
  have hcomplete : MetricComplete P :=
    (Hyperboloid.riemannianMetric_complete (E := LinearModel)).scaleMetric 4 (by norm_num)
    |>.complete
  have hsec (p : P.M) (v w : TangentSpace (𝓡 3) p) (hv : LinearIndependent ℝ ![v, w]) :
      Geometry.Riemannian.sectionalCurvature P.metric p v w = -(1 / 4 : ℝ) := by
    have hs := Geometry.Riemannian.sectionalCurvature_scaleMetric (I := 𝓡 3)
      (M := Hyperboloid LinearModel) 4 (by norm_num) Hyperboloid.riemannianMetric p v w
    have hmodel := Hyperboloid.sectionalCurvature_eq_neg_one (E := LinearModel) p v w hv
    exact hs.trans ((congrArg (fun z : ℝ => (4 : ℝ)⁻¹ * z) hmodel).trans (by norm_num))
  obtain ⟨hfinite, hlim, hvol, _, _⟩ := (identityCharts P).hyperbolic_core_volume_ratio
    C hC (by simp) hcomplete hsec
  let ρ := Geometry.Collapse.curvatureRadius P.metric P.basepoint
  change ∀ᶠ _ : ℕ in atTop, ρ ≠ ⊤ at hfinite
  change Tendsto (fun _ : ℕ => ρ.toReal) atTop (𝓝 2) at hlim
  have heq : ρ.toReal = 2 := tendsto_nhds_unique tendsto_const_nhds hlim
  exact ⟨(ENNReal.ofReal_toReal (eventually_const.mp hfinite)).symm.trans
    (congrArg ENNReal.ofReal heq), hvol⟩

end DifferentialGeometry.CheegerGromovCompactness
