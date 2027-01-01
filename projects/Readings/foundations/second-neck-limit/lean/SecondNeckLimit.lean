import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalCurvatureDerivativeBounds
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Scaling
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.IncompleteLocal
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PointedPinchingLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.SliceKernelInputs_S53
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalBackwardFlow
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapScalar
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.InverseSqrtScalarDistance
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
import DifferentialGeometry.Geometry.Metric.RestrictionDistance
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Geometry.Curvature.RicciRestriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RmNormFromEigenvalues
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HamiltonIveyPinching
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.RicciLowerBound
import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Convergence
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.CurvatureOperator
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullbackScaling
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.ScalarConvergence
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.TensorConvergence
import Mathlib.Topology.Algebra.Order.Field
import DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius.Local
import DifferentialGeometry.Geometry.Metric.IntrinsicInjectivityRadius
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.InjectivityRadius
import DifferentialGeometry.Geometry.Neck.BallVolume
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckRegionBoundary
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.VolumeTransport
import DifferentialGeometry.Geometry.Measure.BallComparison
import DifferentialGeometry.Geometry.Metric.Distance.MetricLocality
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.AmbientQuadraticControl
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Subsequence
import DifferentialGeometry.Geometry.Measure.OpenSubtypeVolume
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.KL70B12Slice_O47
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.KL70B3Cone_O39
import DifferentialGeometry.Geometry.Neck.ScalarDistanceBarrier
import DifferentialGeometry.Geometry.Curvature.OperatorScaling
import DifferentialGeometry.Geometry.Metric.Segment
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.Background
import Mathlib.Topology.MetricSpace.Completion
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.ScalarRescaling
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabTerminalConvergence
import DifferentialGeometry.Geometry.Curvature.ScalarPullback

/-!
# Curvature at the distance scale of a finite escape ray

A genuine ε-neck is defined on an axial interval of half-length ε⁻¹ in
scalar-curvature units. A point of much larger scalar curvature must lie
outside all strictly shorter slabs. The full length yields a quantitative
lower bound along every neck center on an isometric ray with scalar escape.
-/

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Book.EscapeRay

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]

/-- The full normalized half-length of a neck bounds the distance to every
point whose scalar exceeds the chart's scalar upper bound. -/
theorem distance_to_higher_scalar (g : SmoothRiemannianMetric ThreeModel M)
    {eps : ℝ} {x y : M} (N : SpatialNeck g eps x)
    (hh : (1 + 4323 * eps) * metricScalarAt g x < metricScalarAt g y) :
    ENNReal.ofReal (eps⁻¹ * Real.sqrt (1 - eps) / Real.sqrt (metricScalarAt g x)) ≤
      riemannianEDistOf g x y := by
  let k := Real.sqrt (1 - eps) / Real.sqrt (metricScalarAt g x)
  have hk : 0 < k := div_pos (Real.sqrt_pos.mpr (by linarith [N.eps_small]))
    (Real.sqrt_pos.mpr N.Q_pos)
  have hk' : eps⁻¹ * Real.sqrt (1 - eps) / Real.sqrt (metricScalarAt g x) = eps⁻¹ * k := by
    dsimp [k]; ring
  rw [hk']
  by_contra! hshort
  let d := (riemannianEDistOf g x y).toReal
  have hfinite := ne_top_of_lt hshort
  have hupper : d < eps⁻¹ * k := by
    have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hshort
    rwa [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr N.eps_pos.le) hk.le)] at h
  obtain ⟨r,hdr,hr⟩ := exists_between ((div_lt_iff₀ hk).mpr hupper)
  have hrp : 0 < r := (div_nonneg ENNReal.toReal_nonneg hk.le).trans_lt hdr
  have hx : y ∈ riemannianBallOf g x
      (r * Real.sqrt (1 - eps) / Real.sqrt (metricScalarAt g x)) := by
    change riemannianEDistOf _ _ _ < ENNReal.ofReal _
    rw [show r * Real.sqrt (1 - eps) / Real.sqrt (metricScalarAt g x) = r * k by dsimp [k]; ring,
      ← ENNReal.ofReal_toReal hfinite]
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hrp hk)).mpr ((div_lt_iff₀ hk).mp hdr)
  have hslab := N.ball_subset_image_slab hrp hr hx
  have inNeck : y ∈ N.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) := by
    apply image_mono _ hslab
    intro z hz
    exact ⟨hz.1, by constructor <;> linarith [hz.2.1,hz.2.2]⟩
  exact (not_lt_of_ge (N.scalar_bounds_on_image_window inNeck).2) hh

/-- A unit-speed isometric ray ending at a finite parameter. -/
def UnitRay (g : SmoothRiemannianMetric ThreeModel M) (γ : ℝ → M) (b : ℝ) : Prop :=
  ∀ s ∈ Ico (0 : ℝ) b, ∀ t ∈ Ico (0 : ℝ) b,
    riemannianEDistOf g (γ s) (γ t) = ENNReal.ofReal |s - t|

/-- At any ε-neck on a finite ray with unbounded terminal scalar, the
remaining length is strictly larger than the neck half-length measured
in the unscaled metric. In particular the scaled scalar exceeds
(1−ε)/ε² at every such center. -/
theorem scalar_times_remaining_distance_sq (g : SmoothRiemannianMetric ThreeModel M)
    (γ : ℝ → M) {b eps s : ℝ} (hray : UnitRay g γ b)
    (hblow : Tendsto (fun t => metricScalarAt g (γ t)) (𝓝[<] b) atTop)
    (hs : s ∈ Ico (0 : ℝ) b) (N : SpatialNeck g eps (γ s)) :
    (1 - eps) / eps ^ 2 < metricScalarAt g (γ s) * (b - s) ^ 2 := by
  have hsafter : ∀ᶠ t in 𝓝[<] b, s < t :=
    (eventually_gt_nhds hs.2).filter_mono nhdsWithin_le_nhds
  have hbefore : ∀ᶠ t in 𝓝[<] b, t < b := self_mem_nhdsWithin
  have hhigh := hblow.eventually (eventually_gt_atTop ((1 + 4323 * eps) * metricScalarAt g (γ s)))
  obtain ⟨t,⟨hst,htb⟩,hR⟩ := ((hsafter.and hbefore).and hhigh).exists
  have hit := distance_to_higher_scalar g N hR
  rw [hray s hs t ⟨hs.1.trans hst.le,htb⟩, abs_of_nonpos (sub_nonpos.mpr hst.le),
    neg_sub] at hit
  have hdist := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hst.le)).mp hit
  have hk := Real.sqrt_pos.mpr N.Q_pos
  have hlen := (div_lt_iff₀ hk).mp (hdist.trans_lt (sub_lt_sub_right htb s))
  have he : 0 < eps := N.eps_pos
  have hunit : 0 < 1 - eps := by linarith [N.eps_small]
  have hleft : 0 ≤ eps⁻¹ * Real.sqrt (1 - eps) := by positivity
  have hsq := pow_lt_pow_left₀ hlen hleft (by norm_num : 2 ≠ 0)
  rw [mul_pow, mul_pow, Real.sq_sqrt hunit.le, Real.sq_sqrt N.Q_pos.le] at hsq
  calc (1 - eps) / eps ^ 2 = eps⁻¹ ^ 2 * (1 - eps) := by rw [inv_pow]; ring
    _ < metricScalarAt g (γ s) * (b - s) ^ 2 := by linarith only [hsq]

/-- The mark in the metric divided by its squared remaining distance has
positive scalar with a bound determined by the actual neck accuracy. -/
theorem scalar_in_endpoint_units (g : SmoothRiemannianMetric ThreeModel M)
    (γ : ℝ → M) {b eps s : ℝ} (hray : UnitRay g γ b)
    (hblow : Tendsto (fun t => metricScalarAt g (γ t)) (𝓝[<] b) atTop)
    (hs : s ∈ Ico (0 : ℝ) b) (N : SpatialNeck g eps (γ s)) :
    (1 - eps) / eps ^ 2 < metricScalarAt
      (scaleMetric ((b - s) ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos (sub_pos.mpr hs.2))) g) (γ s) := by
  rw [metricScalarAt_scaleMetric, inv_inv]
  simpa only [mul_comm] using scalar_times_remaining_distance_sq g γ hray hblow hs N

/-- The remaining unit-speed length really is the distance to a single point
of the metric completion. Scalar escape excludes every smooth point of the
original manifold as this endpoint. Each neck on the original ray yields
the quantitative bound using distance in the completion itself. -/
theorem missing_endpoint_and_scalar_bound
    {X : Type*} [MetricSpace X] [ChartedSpace ThreeSpace X] [IsManifold ThreeModel ∞ X]
    (g : SmoothRiemannianMetric ThreeModel X)
    (hmetric : ∀ x y : X, edist x y = riemannianEDistOf g x y)
    (γ : ℝ → X) {b : ℝ} (hb : 0 < b) (hray : UnitRay g γ b)
    (hblow : Tendsto (fun t => metricScalarAt g (γ t)) (𝓝[<] b) atTop) :
    ∃ q : UniformSpace.Completion X,
      q ∉ range (fun x : X => (x : UniformSpace.Completion X)) ∧
      Tendsto (fun t : Ico (0 : ℝ) b => (γ t : UniformSpace.Completion X))
        (comap (Subtype.val : Ico (0 : ℝ) b → ℝ) (𝓝 b)) (𝓝 q) ∧
      ∀ s : Ico (0 : ℝ) b, dist (γ s : UniformSpace.Completion X) q = b - s ∧
        ∀ eps : ℝ, SpatialNeck g eps (γ s) →
          (1 - eps) / eps ^ 2 < metricScalarAt g (γ s) *
            dist (γ s : UniformSpace.Completion X) q ^ 2 := by
  have iso : Isometry (fun s : Ico (0 : ℝ) b => γ s) := by
    apply Isometry.of_dist_eq
    intro s t
    have e := hray s s.2 t t.2
    rw [← hmetric] at e
    rw [dist_edist, e, Subtype.dist_eq, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _)]
  let L := comap (Subtype.val : Ico (0 : ℝ) b → ℝ) (𝓝 b)
  have hmap : NeBot (map (Subtype.val : Ico (0 : ℝ) b → ℝ) L) := by
    dsimp [L]
    rw [map_comap_setCoe_val]
    exact right_nhdsWithin_Ico_neBot hb
  let _ : NeBot L := hmap.of_map
  have val : Tendsto (Subtype.val : Ico (0 : ℝ) b → ℝ) L (𝓝[<] b) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_comap, Eventually.of_forall fun s => s.2.2⟩
  obtain ⟨q, hq, hdist⟩ := Geometry.exists_completion_endpoint_of_isometry hb iso
  refine ⟨q, ?_, hq, ?_⟩
  · rintro ⟨z, hz⟩
    exact (UniformSpace.Completion.ne_coe_of_tendsto_atTop (f := metricScalarAt g)
      hq (hblow.comp val) z (metricScalar_smooth g).continuous.continuousAt) hz.symm
  · intro s
    rw [dist_comm, hdist s]
    exact ⟨rfl, fun _ N => scalar_times_remaining_distance_sq g γ hray hblow s.2 N⟩

end RicciFlow.Book.EscapeRay

/-!
# Compact comparison balls at moving marks of a punctured end

The mark approaches a missing completion point, so no single compact subset
contains the tail. Its own intrinsic ball is compact if the radius is less
than the distance to the puncture and the enclosing completion ball is compact.
A positive limit of scalar times squared distance supplies a uniform
scalar-normalized radius for these compact balls.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Book.ConeMark

/-- Every closed ball that fits strictly away from the only possible missing
point in a compact completion ball is already compact before completion. -/
theorem compact_ball_away_from_vertex {X : Type*} [MetricSpace X]
    (q : UniformSpace.Completion X) {a : ℝ} (hK : IsCompact (Metric.closedBall q a))
    (hcover : Metric.closedBall q a ⊆ insert q
      (range (fun x : X => (x : UniformSpace.Completion X))))
    (x : X) {r : ℝ} (hbefore : r < dist (x : UniformSpace.Completion X) q)
    (hinside : dist (x : UniformSpace.Completion X) q + r ≤ a) :
    IsCompact (Metric.closedBall x r) := by
  let C := Metric.closedBall (x : UniformSpace.Completion X) r
  have hsub : C ⊆ Metric.closedBall q a := by
    intro z hz
    exact (dist_triangle z (x : UniformSpace.Completion X) q).trans
      (by linarith only [hinside, show dist z (x : UniformSpace.Completion X) ≤ r from hz])
  have hsmooth : C ⊆ range (fun x : X => (x : UniformSpace.Completion X)) := by
    intro z hz
    rcases hcover (hsub hz) with h | h
    · have hx : dist (x : UniformSpace.Completion X) q ≤ r := by
        simpa only [h, dist_comm] using (show dist z (x : UniformSpace.Completion X) ≤ r from hz)
      exact (not_lt_of_ge hx hbefore).elim
    · exact h
  have heq : (fun z : X => (z : UniformSpace.Completion X)) ⁻¹' C = Metric.closedBall x r := by
    ext z
    simp only [C, mem_preimage, Metric.mem_closedBall, UniformSpace.Completion.dist_eq]
  rw [← heq]
  exact ((UniformSpace.Completion.isUniformInducing_coe X).isInducing.isCompact_preimage_iff
    hsmooth).mpr (hK.of_isClosed_subset Metric.isClosed_closedBall hsub)

/-- Compare the scalar radius with the intrinsic distance to the puncture.
The interval endpoints leave room to transfer a fourfold comparison ball. -/
theorem fourfold_radius_fits {R d L : ℝ} (hR : 0 < R) (hd : 0 < d) (hL : 0 < L)
    (hlower : L / 4 ≤ R * d ^ 2) :
    4 * (Real.sqrt L / 16) / Real.sqrt R ≤ d / 2 := by
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hR)).mpr
  apply le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity)
  rw [mul_pow, div_pow, Real.sq_sqrt hL.le, mul_pow, div_pow, Real.sq_sqrt hR.le]
  nlinarith only [hlower]

/-- A positive scalar limit in distance units yields compact scalar-scale
comparison balls individually around the moving marks. -/
theorem compact_buffers_at_moving_marks
    {X : Type*} [MetricSpace X] [ChartedSpace ThreeSpace X] [IsManifold ThreeModel ∞ X]
    (g : SmoothRiemannianMetric ThreeModel X)
    (hmetric : ∀ x y : X, edist x y = riemannianEDistOf g x y)
    (q : UniformSpace.Completion X) (hq : q ∉ range (fun x : X => (x : UniformSpace.Completion X)))
    {a : ℝ} (ha : 0 < a) (hK : IsCompact (Metric.closedBall q a))
    (hcover : Metric.closedBall q a ⊆ insert q
      (range (fun x : X => (x : UniformSpace.Completion X))))
    (x : ℕ → X) (hx : Tendsto (fun n => (x n : UniformSpace.Completion X)) atTop (𝓝 q))
    (hR : Tendsto (fun n => metricScalarAt g (x n)) atTop atTop)
    {L : ℝ} (hL : 0 < L)
    (hprod : Tendsto (fun n => metricScalarAt g (x n) *
      dist (x n : UniformSpace.Completion X) q ^ 2)
      atTop (𝓝 L)) :
    ∀ᶠ n in atTop, 2 ≤ metricScalarAt g (x n) ∧
      IsCompact (riemannianClosedBallOf g (x n) (4 * (Real.sqrt L / 16) /
        Real.sqrt (metricScalarAt g (x n)))) := by
  let d := fun n => dist (x n : UniformSpace.Completion X) q
  have hdist : Tendsto d atTop (𝓝 0) := by
    simpa only [dist_self] using hx.dist (tendsto_const_nhds (x := q))
  filter_upwards [hR.eventually (eventually_ge_atTop 2),
    hdist.eventually (eventually_lt_nhds (by linarith : 0 < a/2)),
    hprod.eventually (eventually_gt_nhds (by linarith : L/4 < L))] with n high short lower
  let R := metricScalarAt g (x n)
  let r := 4 * (Real.sqrt L / 16) / Real.sqrt R
  have hp : 0 < d n := dist_pos.mpr (fun h => hq ⟨x n,h⟩)
  have hRp : 0 < R := lt_of_lt_of_le (by norm_num) high
  have hfit : r ≤ d n / 2 := fourfold_radius_fits hRp hp hL lower.le
  have hcompact := compact_ball_away_from_vertex q hK hcover (x n) (r := r)
    (lt_of_le_of_lt hfit (by linarith only [hp])) (by linarith only [short,hfit,hp])
  have heq : riemannianClosedBallOf g (x n) r = Metric.closedBall (x n) r := by
    ext y
    change riemannianEDistOf g (x n) y ≤ ENNReal.ofReal r ↔ dist y (x n) ≤ r
    rw [← hmetric, edist_dist, ENNReal.ofReal_le_ofReal_iff (by dsimp only [r]; positivity),
      dist_comm]
  exact ⟨high, heq ▸ hcompact⟩

end RicciFlow.Book.ConeMark

/-!
# Transport moving cone marks through the first pointed limit

A diagonal of genuine comparison maps carries each late mark and a surrounding
ball into an actual source manifold. Curvature-normalized and distance-normalized
coordinates differ by a factor tending to a finite, strictly positive number.
This yields ball capture and two-sided distance comparisons at a fixed fraction
of the remaining distance to the end.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Book.ConeMark

universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

private theorem radius_comparison {q d L : ℝ} (hq : 0 < q) (hd : 0 < d) (hL : 0 < L)
    (hlower : L / 4 ≤ q * d ^ 2) (hupper : q * d ^ 2 ≤ 4 * L) :
    Real.sqrt L / 2 ≤ Real.sqrt q * d ∧ Real.sqrt q * d ≤ 2 * Real.sqrt L := by
  constructor
  · apply le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity)
    rw [div_pow, mul_pow, Real.sq_sqrt hL.le, Real.sq_sqrt hq.le]
    norm_num
    exact hlower
  · apply le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hq.le, Real.sq_sqrt hL.le]
    norm_num
    exact hupper

variable (X : PointedRiemannianSeq.{u, 0, 0} ThreeModel)
  (f : ℕ → ℕ) (L : PointedRiemannianManifold.{u, 0, 0} ThreeModel)
  (maps : PointedRiemannianConvergenceMaps X L f)

/-- The actual map on the open part W of the first limit, at a chosen index. -/
abbrev markMap (W : TopologicalSpace.Opens L.M) (i : ℕ) :
    W → (X.obj (f i)).M := fun y => maps.partialDiffeomorph i (y : L.M)

/-- Captured target ball and metric distortion on a source ball. All distances
are those of the first pointed limits, measured on the indicated manifolds. -/
structure NeighborhoodComparison (W : TopologicalSpace.Opens L.M) (x : W)
    (d : ℝ) (j n : ℕ) : Prop where
  mark_valid : (x : L.M) ∈ maps.source j
  source_valid : ∀ y ∈ riemannianClosedBallOf (L.metric.restrictOpen W) x (d / 256),
    (y : L.M) ∈ maps.source j
  covers : riemannianClosedBallOf (X.obj (f j)).metric (markMap X f L maps W j x) (d / 128) ⊆
    markMap X f L maps W j '' (riemannianClosedBallOf (L.metric.restrictOpen W) x (d / 8) ∩
      {y : W | (y : L.M) ∈ maps.source j})
  distance : ∀ y ∈ riemannianClosedBallOf (L.metric.restrictOpen W) x (d / 256),
    ∀ z ∈ riemannianClosedBallOf (L.metric.restrictOpen W) x (d / 256),
    let p := markMap X f L maps W j
    let d₁ := (riemannianEDistOf (L.metric.restrictOpen W) y z).toReal
    let d₂ := (riemannianEDistOf (X.obj (f j)).metric (p y) (p z)).toReal
    Real.sqrt (1 - 1 / ((n : ℝ) + 2)) * d₁ ≤ d₂ ∧
      d₂ ≤ Real.sqrt (1 + 1 / ((n : ℝ) + 2)) * d₁

/-- Transfer the mark, the limiting value of scalar times squared distance, and
a fixed-size neighborhood in distance-to-end units through one diagonal of
the original comparison charts. The required compact balls are supplied by
the punctured-end geometry after deleting a finite initial segment. -/
theorem diagonal_in_distance_units (conv : MetricConvergenceData maps)
    (hcanonical : ∀ i, conv.domain i = CanonicalMetricCompactness.canonicalSourceData maps i)
    (W : TopologicalSpace.Opens L.M) (x : ℕ → W) (d : ℕ → ℝ) (hd : ∀ n, 0 < d n)
    {A : ℝ} (hA : 0 < A) (hQ : ∀ n, 2 ≤ metricScalarAt L.metric (x n : L.M))
    (hcompact : ∀ n, IsCompact (riemannianClosedBallOf (L.metric.restrictOpen W) (x n)
      (4 * (Real.sqrt A / 16) / Real.sqrt (metricScalarAt L.metric (x n : L.M)))))
    (hprod : Tendsto (fun n => metricScalarAt L.metric (x n : L.M) * (d n) ^ 2) atTop (𝓝 A)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      let R := fun n => metricScalarAt (X.obj (f (k n))).metric (markMap X f L maps W (k n) (x n))
      (∀ n, 1 ≤ R n) ∧
      Tendsto (fun n => R n / metricScalarAt L.metric (x n : L.M)) atTop (𝓝 1) ∧
      Tendsto (fun n => R n * (d n) ^ 2) atTop (𝓝 A) ∧
      ∀ᶠ n in atTop, NeighborhoodComparison X f L maps W (x n) (d n) (k n) n := by
  let a := Real.sqrt A / 16
  have ha : 0 < a := div_pos (Real.sqrt_pos.mpr hA) (by norm_num)
  obtain ⟨k, hk, hq, ratio, balls⟩ :=
    exists_scalar_rescaled_source_comparison X f L maps conv hcanonical W x ha hQ hcompact
  let R := fun n => metricScalarAt (X.obj (f (k n))).metric (markMap X f L maps W (k n) (x n))
  have transferred : Tendsto (fun n => R n * (d n) ^ 2) atTop (𝓝 A) := by
    have h := ratio.mul hprod
    rw [one_mul] at h
    apply h.congr
    intro n
    have hn : metricScalarAt L.metric (x n : L.M) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (by norm_num) (hQ n))
    dsimp only [R,markMap]
    field_simp
  refine ⟨k,hk,hq,ratio,transferred,?_⟩
  filter_upwards [transferred.eventually (eventually_gt_nhds (by linarith : A / 4 < A)),
    transferred.eventually (eventually_lt_nhds (by linarith : A < 4 * A))] with n hlo hhi
  let g := L.metric.restrictOpen W
  let h := (X.obj (f (k n))).metric
  let mapN := markMap X f L maps W (k n)
  have hR : 0 < R n := lt_of_lt_of_le zero_lt_one (hq n)
  have sqpos := Real.sqrt_pos.mpr hR
  obtain ⟨low, high⟩ := radius_comparison hR (hd n) hA hlo.le hhi.le
  have src : riemannianClosedBallOf g (x n) (d n / 256) ⊆
      riemannianClosedBallOf (scaleMetric (R n) hR g) (x n) (a / 8) := by
    rw [← riemannianClosedBallOf_scaleMetric (R n) hR g (x n) (d n / 256)]
    apply riemannianClosedBallOf_mono
    dsimp only [a]
    linarith only [high]
  have tgt : riemannianClosedBallOf h (mapN (x n)) (d n / 128) ⊆
      riemannianClosedBallOf (scaleMetric (R n) hR h) (mapN (x n)) (a / 4) := by
    rw [← riemannianClosedBallOf_scaleMetric (R n) hR h (mapN (x n)) (d n / 128)]
    apply riemannianClosedBallOf_mono
    dsimp only [a]
    linarith only [high]
  have outer : riemannianClosedBallOf (scaleMetric (R n) hR g) (x n) a ⊆
      riemannianClosedBallOf g (x n) (d n / 8) := by
    rw [← riemannianClosedBallOf_scaleMetric (R n) hR g (x n) (d n / 8)]
    apply riemannianClosedBallOf_mono
    dsimp only [a]
    linarith only [low]
  obtain ⟨_, valid, _, capture, compare⟩ := balls n
  have onSource (y : W) (hy : y ∈ riemannianClosedBallOf g (x n) (d n / 256)) :
      (y : L.M) ∈ maps.source (k n) := by
    have := valid (riemannianClosedBallOf_mono _ _ (by linarith : a / 8 ≤ a) (src hy))
    exact this.2
  refine ⟨onSource _ ?_, onSource, ?_, ?_⟩
  · change riemannianEDistOf _ _ _ ≤ _
    rw [riemannianEDistOf_self]
    exact bot_le
  · intro z hz
    obtain ⟨y,hy,heq⟩ := capture (tgt hz)
    exact ⟨y,⟨outer hy,(valid hy).2⟩,heq⟩
  · intro y hy z hz
    have hh := compare y (src hy) z (src hz)
    change Real.sqrt (1 - 1 / ((n : ℝ) + 2)) *
      (riemannianEDistOf (scaleMetric (R n) hR g) y z).toReal ≤
      (riemannianEDistOf (scaleMetric (R n) hR h) (mapN y) (mapN z)).toReal ∧
      (riemannianEDistOf (scaleMetric (R n) hR h) (mapN y) (mapN z)).toReal ≤
      Real.sqrt (1 + 1 / ((n : ℝ) + 2)) *
        (riemannianEDistOf (scaleMetric (R n) hR g) y z).toReal at hh
    simp only [edistOf_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal sqpos.le] at hh
    exact ⟨(mul_le_mul_iff_right₀ sqpos).mp ((mul_left_comm _ _ _).ge.trans hh.1),
      (mul_le_mul_iff_right₀ sqpos).mp (hh.2.trans (mul_left_comm _ _ _).le)⟩

end RicciFlow.Book.ConeMark

/-!
# Return the second cone dilation to the physical manifolds

If the first normalized metric is Qg and d is the remaining distance in
that first limit, the second physical length is d/√Q. The exact rescaling
identities distinguish this length from the new mark's own scalar radius.
-/

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Book.ConeMark

universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- The first pointed sequence comes from these unscaled metrics and positive
curvature factors on their actual carriers. -/
structure PhysicalSlices (X : PointedRiemannianSeq.{u, 0, 0} ThreeModel) where
  metric : ∀ i, SmoothRiemannianMetric ThreeModel (X.obj i).M
  Q : ℕ → ℝ
  positive : ∀ i, 0 < Q i
  rescale : ∀ i, (X.obj i).metric = scaleMetric (Q i) (positive i) (metric i)

variable {X : PointedRiemannianSeq.{u, 0, 0} ThreeModel}

/-- The length d in the first pointed normalization, in physical units. -/
def PhysicalSlices.secondRadius (D : PhysicalSlices X) (i : ℕ) (d : ℝ) : ℝ :=
  d / Real.sqrt (D.Q i)

/-- The physical metric in the second length units has the same marked scalar
as the first metric in the remaining-distance units. -/
theorem physical_scalar_identity (D : PhysicalSlices X) (i : ℕ) (z : (X.obj i).M) (d : ℝ) :
    metricScalarAt (D.metric i) z * (D.secondRadius i d) ^ 2 =
      metricScalarAt (X.obj i).metric z * d ^ 2 := by
  rw [D.rescale i, metricScalarAt_scaleMetric, PhysicalSlices.secondRadius, div_pow,
    Real.sq_sqrt (D.positive i).le]
  ring

/-- On a sequence of represented moving marks, the physical scalar in second
distance units tends to A. A window of θ scalar-time units consequently has
duration tending to θ/A in second distance-time units. -/
theorem physical_scalar_and_time (D : PhysicalSlices X) (i : ℕ → ℕ)
    (z : ∀ n, (X.obj (i n)).M) (d : ℕ → ℝ) (hd : ∀ n, 0 < d n)
    {A : ℝ} (hA : 0 < A)
    (hprod : Tendsto (fun n => metricScalarAt (X.obj (i n)).metric (z n) * (d n) ^ 2)
      atTop (𝓝 A)) (θ : ℝ) :
    let ℓ := fun n => D.secondRadius (i n) (d n)
    (∀ n, 0 < ℓ n) ∧
    Tendsto (fun n => metricScalarAt (D.metric (i n)) (z n) * (ℓ n) ^ 2) atTop (𝓝 A) ∧
    Tendsto (fun n => (θ / metricScalarAt (D.metric (i n)) (z n)) / (ℓ n) ^ 2)
      atTop (𝓝 (θ / A)) := by
  intro ℓ
  have hphysical : Tendsto (fun n => metricScalarAt (D.metric (i n)) (z n) * (ℓ n) ^ 2)
      atTop (𝓝 A) := hprod.congr (fun n => (physical_scalar_identity D (i n) (z n) (d n)).symm)
  refine ⟨fun n => div_pos (hd n) (Real.sqrt_pos.mpr (D.positive _)), hphysical, ?_⟩
  exact ((tendsto_const_nhds (x := θ)).div hphysical hA.ne').congr (fun n => (div_div _ _ _).symm)

/-- A positive lower bound for the first age QᵢTᵢ suffices for the much
smaller second radius to be sub-square-root-time. -/
theorem sub_time_scale_of_first_age (D : PhysicalSlices X) (i : ℕ → ℕ)
    (T d : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hd : ∀ n, 0 < d n) (hd0 : Tendsto d atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hage : ∀ᶠ n in atTop, c ≤ D.Q (i n) * T n) :
    Tendsto (fun n => D.secondRadius (i n) (d n) / Real.sqrt (T n)) atTop (𝓝 0) := by
  have upper := hd0.div_const (Real.sqrt c)
  rw [zero_div] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Eventually.of_forall fun n => by
      exact div_nonneg (div_nonneg (hd n).le (Real.sqrt_nonneg _)) (Real.sqrt_pos.mpr (hT n)).le
  · filter_upwards [hage] with n hn
    rw [PhysicalSlices.secondRadius, div_div]
    apply div_le_div_of_nonneg_left (hd n).le (Real.sqrt_pos.mpr hc)
    rw [← Real.sqrt_mul (D.positive _).le]
    exact Real.sqrt_le_sqrt hn

/-- On the corresponding original physical slice, the actual target ball of
radius ℓ/128 lies in the comparison image. The source radius d / 8 is measured
in the first limit's own metric. -/
theorem physical_target_ball (D : PhysicalSlices X) (f : ℕ → ℕ)
    (L : PointedRiemannianManifold.{u, 0, 0} ThreeModel)
    (maps : PointedRiemannianConvergenceMaps X L f) (W : TopologicalSpace.Opens L.M) (x : W)
    {d : ℝ} {j n : ℕ} (h : NeighborhoodComparison X f L maps W x d j n) :
    riemannianClosedBallOf (D.metric (f j)) (markMap X f L maps W j x)
      (D.secondRadius (f j) d / 128) ⊆
      markMap X f L maps W j '' (riemannianClosedBallOf (L.metric.restrictOpen W) x (d / 8) ∩
        {y : W | (y : L.M) ∈ maps.source j}) := by
  have hcover := h.covers
  rw [D.rescale] at hcover
  have hr : d / 128 = Real.sqrt (D.Q (f j)) * (D.secondRadius (f j) d / 128) := by
    dsimp only [PhysicalSlices.secondRadius]
    field_simp [(Real.sqrt_pos.mpr (D.positive _)).ne']
  rw [hr, riemannianClosedBallOf_scaleMetric] at hcover
  exact hcover

end RicciFlow.Book.ConeMark

/-!
# Choose the source manifolds for a punctured cone end

The end theorem supplies a compact neighborhood of its completion point and
an upper curvature bound on selected points of its ray. Compactness of a real
interval and then the diagonal comparison select a single sequence of original
manifolds, their marks and surrounding balls.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Book.ConeMark

universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable (X : PointedRiemannianSeq.{u, 0, 0} ThreeModel) (f : ℕ → ℕ)
  (L : PointedRiemannianManifold.{u, 0, 0} ThreeModel)
  (maps : PointedRiemannianConvergenceMaps X L f)

/-- One sequence of original comparison marks, with the limit and every
physical target index recorded. -/
structure MarkedEnd (W : TopologicalSpace.Opens L.M) (γ : ℝ → L.M) (b c : ℝ) where
  times : ℕ → Ico (0 : ℝ) b
  marks : ℕ → W
  represented : ∀ n, (marks n : L.M) = γ (times n)
  reaches : Tendsto (fun n => (times n : ℝ)) atTop (𝓝 b)
  rows : ℕ → ℕ
  rows_strict : StrictMono rows
  scalarLimit : ℝ
  lower : c ≤ scalarLimit
  positive : 0 < scalarLimit
  ray_product : Tendsto (fun n => metricScalarAt L.metric (marks n : L.M) *
    (b - times n) ^ 2) atTop (𝓝 scalarLimit)
  scalar_ratio : Tendsto (fun n => metricScalarAt (X.obj (f (rows n))).metric
    (markMap X f L maps W (rows n) (marks n)) / metricScalarAt L.metric (marks n : L.M))
    atTop (𝓝 1)
  source_product : Tendsto (fun n => metricScalarAt (X.obj (f (rows n))).metric
    (markMap X f L maps W (rows n) (marks n)) * (b - times n) ^ 2) atTop (𝓝 scalarLimit)
  charts : ∀ᶠ n in atTop,
    NeighborhoodComparison X f L maps W (marks n) (b - times n) (rows n) n

private local instance (L : PointedRiemannianManifold.{u, 0, 0} ThreeModel) : RegularSpace L.M := by
  let _ : EMetricSpace L.M := L.emetricSpace
  infer_instance

/-- A compact punctured completion neighborhood and the two scalar bounds from
a geometric end yield a diagonal of actual original pointed charts. -/
theorem diagonal_from_punctured_end (conv : MetricConvergenceData maps)
    (hcanonical : ∀ i, conv.domain i = CanonicalMetricCompactness.canonicalSourceData maps i)
    (W : TopologicalSpace.Opens L.M) (γ : ℝ → L.M) {b c : ℝ} (hc : 0 < c)
    (hW : PathConnectedSpace W) :
    let _ : PathConnectedSpace W := hW
    let mW : MetricSpace W :=
      let _ : PseudoMetricSpace W := (L.metric.restrictOpen W).toPseudoMetricSpace
      MetricSpace.ofT0PseudoMetricSpace W
    let _ : MetricSpace W := mW
    let _ : PseudoMetricSpace W := mW.toPseudoMetricSpace
    let _ : UniformSpace W := mW.toPseudoMetricSpace.toUniformSpace
    let eW : PseudoEMetricSpace W :=
      @PseudoMetricSpace.toPseudoEMetricSpace W mW.toPseudoMetricSpace
    let _ : WeakPseudoEMetricSpace W := @PseudoEMetricSpace.toWeakPseudoEMetricSpace W eW
    ∀ q : UniformSpace.Completion W, ∀ a : ℝ, 0 < a →
      q ∉ range (fun y : W => (y : UniformSpace.Completion W)) →
      IsCompact (Metric.closedBall q a) →
      Metric.closedBall q a ⊆ insert q (range (fun y : W => (y : UniformSpace.Completion W))) →
      ∀ x : ℕ → W, ∀ times : ℕ → Ico (0 : ℝ) b, (∀ n, (x n : L.M) = γ (times n)) →
      Tendsto (fun n => (times n : ℝ)) atTop (𝓝 b) →
      Tendsto (fun n => (x n : UniformSpace.Completion W)) atTop (𝓝 q) →
      (∀ n, dist (x n : UniformSpace.Completion W) q = b - times n) →
      Tendsto (fun n => metricScalarAt (L.metric.restrictOpen W) (x n)) atTop atTop →
      (∀ᶠ n in atTop, c ≤ metricScalarAt (L.metric.restrictOpen W) (x n) * (b - times n) ^ 2) →
      (∃ B : ℝ, ∀ᶠ n in atTop,
        metricScalarAt (L.metric.restrictOpen W) (x n) * (b - times n) ^ 2 ≤ B) →
      Nonempty (MarkedEnd X f L maps W γ b c) := by
  intro _ mW _ _ _ _ _ q a ha hq hK hcover x times hx reaches tends distQ high lower ⟨B, upper⟩
  let val := fun n => metricScalarAt (L.metric.restrictOpen W) (x n) * (b - times n) ^ 2
  have both : ∀ᶠ n in atTop, val n ∈ Icc c B := lower.and upper
  obtain ⟨A, hA, φ, hφ, hval⟩ := isCompact_Icc.tendsto_subseq' both.frequently
  have hpos := hc.trans_le hA.1
  have byDistance : Tendsto (fun n => metricScalarAt (L.metric.restrictOpen W) (x (φ n)) *
      dist (x (φ n) : UniformSpace.Completion W) q ^ 2) atTop (𝓝 A) := by
    change Tendsto (fun n => metricScalarAt (L.metric.restrictOpen W) (x (φ n)) *
      (b - times (φ n)) ^ 2) atTop (𝓝 A) at hval
    simpa only [distQ] using hval
  have buffers := compact_buffers_at_moving_marks (L.metric.restrictOpen W) (fun _ _ => rfl)
    q hq ha hK hcover (x ∘ φ) (tends.comp hφ.tendsto_atTop) (high.comp hφ.tendsto_atTop) hpos
    byDistance
  obtain ⟨N,hN⟩ := eventually_atTop.1 buffers
  let τ := fun n : ℕ => φ (n + N)
  have tendτ : Tendsto τ atTop atTop := hφ.tendsto_atTop.comp (tendsto_add_atTop_nat N)
  have pos n : 0 < b - times (τ n) := sub_pos.mpr (times _).2.2
  have buffer n := hN (n+N) (Nat.le_add_left _ _)
  have product : Tendsto (fun n => metricScalarAt L.metric (x (τ n) : L.M) *
      (b - times (τ n)) ^ 2) atTop (𝓝 A) := by
    have hh : Tendsto (fun n => val (φ (n+N))) atTop (𝓝 A) :=
      hval.comp (tendsto_add_atTop_nat N)
    simpa only [val,Function.comp_apply, metricScalarAt_restrictOpen, τ] using hh
  obtain ⟨k,hk,_,hqr,hprod,hnb⟩ := diagonal_in_distance_units X f L maps conv hcanonical W
    (x ∘ τ) (fun n => b-times (τ n)) pos hpos
    (fun n => by simpa only [Function.comp_def, τ, metricScalarAt_restrictOpen] using (buffer n).1)
    (fun n => by simpa only [Function.comp_def, τ, metricScalarAt_restrictOpen] using (buffer n).2)
    product
  exact ⟨⟨times ∘ τ, x ∘ τ, fun n => hx (τ n), reaches.comp tendτ,
    k, hk, A, hA.1, hpos, product, hqr, hprod, hnb⟩⟩

end RicciFlow.Book.ConeMark

/-!
# The physical observation scale of a marked escape end

A single increasing subsequence of the original manifolds carries the
marked terminal scalar, its distance units, the actual target ball, and
the scale of a possible preceding curvature-time window.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Book.ConeMark

universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {X : PointedRiemannianSeq.{u, 0, 0} ThreeModel} {f : ℕ → ℕ}
  {L : PointedRiemannianManifold.{u, 0, 0} ThreeModel}
  {maps : PointedRiemannianConvergenceMaps X L f}
  {W : TopologicalSpace.Opens L.M} {γ : ℝ → L.M} {b c : ℝ}

/-- A selected point belongs to the original manifold with index f(rows n). -/
abbrev MarkedEnd.originalMark (E : MarkedEnd X f L maps W γ b c) (n : ℕ) :
    (X.obj (f (E.rows n))).M := markMap X f L maps W (E.rows n) (E.marks n)

/-- The statements concern the unscaled physical metrics on the first
observations at the indicated times and the same represented points. -/
def PhysicalConclusion (D : PhysicalSlices X) (T : ℕ → ℝ) (E : MarkedEnd X f L maps W γ b c) :
    Prop :=
  let i := f ∘ E.rows
  let d := fun n => b - E.times n
  let ℓ := fun n => D.secondRadius (i n) (d n)
  let Q₂ := fun n => metricScalarAt (D.metric (i n)) (E.originalMark n)
  StrictMono i ∧ (∀ n, 0 < ℓ n) ∧
    Tendsto (fun n => Q₂ n * (ℓ n) ^ 2) atTop (𝓝 E.scalarLimit) ∧
    Tendsto (fun n => ℓ n / Real.sqrt (T (i n))) atTop (𝓝 0) ∧
    (∀ θ : ℝ, Tendsto (fun n => (θ / Q₂ n) / (ℓ n) ^ 2) atTop (𝓝 (θ / E.scalarLimit))) ∧
    ∀ᶠ n in atTop, riemannianClosedBallOf (D.metric (i n)) (E.originalMark n) (ℓ n / 128) ⊆
      markMap X f L maps W (E.rows n) '' (riemannianClosedBallOf (L.metric.restrictOpen W)
        (E.marks n) (d n / 8) ∩ {y : W | (y : L.M) ∈ maps.source (E.rows n)})

/-- Return a diagonal of moving cone marks to its physical observation
metrics, using only a lower bound for their first rescaled age. -/
theorem physical_conclusion_of_marked_end (D : PhysicalSlices X) (hf : StrictMono f) (T : ℕ → ℝ)
    (hT : ∀ i, 0 < T i) (E : MarkedEnd X f L maps W γ b c)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hage : ∀ᶠ n in atTop, a₀ ≤ D.Q (f n) * T (f n)) :
    PhysicalConclusion D T E := by
  let i := f ∘ E.rows
  let d := fun n => b - E.times n
  have hd n : 0 < d n := sub_pos.mpr (E.times n).2.2
  have hd0 : Tendsto d atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := b)).sub E.reaches
  have htimes := fun θ => physical_scalar_and_time D i E.originalMark d hd E.positive
    E.source_product θ
  refine ⟨hf.comp E.rows_strict, (htimes 1).1, (htimes 1).2.1, ?_, fun θ => (htimes θ).2.2, ?_⟩
  · exact sub_time_scale_of_first_age D i (T ∘ i) d (fun n => hT _) hd hd0 ha₀
      (E.rows_strict.tendsto_atTop.eventually hage)
  · filter_upwards [E.charts] with n H
    exact physical_target_ball D f L maps W (E.marks n) H

end RicciFlow.Book.ConeMark

/-!
# The actual closed stage at a represented second mark

An incoming regular open set may be proper at a singular terminal time. For a
closed smooth slab its terminal regular set is the entire carrier. Thus the
intrinsic comparison ball is the full ambient terminal ball, including every
point even if its witness was first expressed as a subtype.
-/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Book.ConeMark

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} (A : P.ClosedSlab a s)

/-- The terminal subtype's scalar is the scalar of the actual original stage
at the point's underlying location. -/
theorem actual_terminal_scalar (y : (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen) :
    metricScalarAt (A.endpointTerminalLimitMetric P).metric y = A.flow.scalar s y.val :=
  metricScalarAt_restrictOpen _ _ _

/-- Turn a chart capture in the terminal regular open subset of a closed
smooth slab into capture of the full ambient stage ball with the same radius. -/
theorem entire_stage_ball_is_represented {Y : Type*} (K : Set Y)
    (j : Y → (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen)
    (z : (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen) (r : ℝ)
    (hcapture : riemannianClosedBallOf (A.endpointTerminalLimitMetric P).metric z r ⊆ j '' K) :
    riemannianClosedBallOf (A.flow.base.metric s) z.val r ⊆ (fun y => (j y).val) '' K := by
  intro w hw
  have hwreg : w ∈ (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen := by
    change w ∈ (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularRegion
    rw [A.terminalRegularRegion_eq_univ P]
    exact mem_univ _
  let w' : (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen := ⟨w,hwreg⟩
  have hterm : w' ∈ riemannianClosedBallOf (A.endpointTerminalLimitMetric P).metric z r := by
    change riemannianEDistOf _ z w' ≤ ENNReal.ofReal r
    rw [A.riemannianEDistOf_endpointTerminalLimitMetric]
    exact hw
  obtain ⟨y,hy,heq⟩ := hcapture hterm
  exact ⟨y,hy,congrArg Subtype.val heq⟩

end RicciFlow.Book.ConeMark

noncomputable section

open Set Filter Topology
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff NNReal ENNReal

open GC.LongTime GC.LongTime.Ch12 RicciFlow.Book.EscapeRay

namespace RicciFlow.Book.ConeMark

universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

private local instance {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) :
    SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel G.terminalRegularOpen.isOpen)


/-- The first normalized pointed sequence is formed from regular observations
of one and the same surgery flow. -/
def regularSequence {P₀ : OrientedThreeStage.{u}} {g₀ : P₀.Metric}
    (Fs : GC.Interface.RawSurgery P₀ g₀) (sl : ℕ → RegularSlice Fs.observation)
    (x : ∀ i, ((sliceSlabR_O3 Fs (sl i)).restrictIncoming le_rfl (sliceSlabR_O3 Fs (sl i)).lt le_rfl).terminalRegularOpen)
    (hQ : ∀ i, 1 ≤ (sliceSlabR_O3 Fs (sl i)).flow.scalar (sl i).time (x i).val)
    : PointedRiemannianSeq.{u, 0, 0} ThreeModel :=
  ({ obj := fun i =>
          { M := ((sliceSlabR_O3 Fs (sl i)).restrictIncoming le_rfl (sliceSlabR_O3 Fs (sl i)).lt le_rfl).terminalRegularOpen
            basepoint := x i
            metric := scaleMetric ((sliceSlabR_O3 Fs (sl i)).flow.scalar (sl i).time (x i).val)
              (zero_lt_one.trans_le (hQ i)) ((sliceSlabR_O3 Fs (sl i)).endpointTerminalLimitMetric ((sliceHistoryR_O3 Fs (sl i)).stage (Fin.last (sliceHistoryR_O3 Fs (sl i)).eventCount))).metric } } :
        PointedRiemannianSeq.{u, 0, 0} ThreeModel)
/-- The physical metrics are the actual terminal metrics before the first
normalization, restricted to the terminal regular carrier of the closed slab. -/
def regularPhysical {P₀ : OrientedThreeStage.{u}} {g₀ : P₀.Metric}
    (Fs : GC.Interface.RawSurgery P₀ g₀) (sl : ℕ → RegularSlice Fs.observation)
    (x : ∀ i, ((sliceSlabR_O3 Fs (sl i)).restrictIncoming le_rfl (sliceSlabR_O3 Fs (sl i)).lt le_rfl).terminalRegularOpen)
    (hQ : ∀ i, 1 ≤ (sliceSlabR_O3 Fs (sl i)).flow.scalar (sl i).time (x i).val)
    : PhysicalSlices (regularSequence Fs sl x hQ) where
  metric := fun i => ((sliceSlabR_O3 Fs (sl i)).endpointTerminalLimitMetric
    ((sliceHistoryR_O3 Fs (sl i)).stage (Fin.last (sliceHistoryR_O3 Fs (sl i)).eventCount))).metric
  Q := fun i => (sliceSlabR_O3 Fs (sl i)).flow.scalar (sl i).time (x i).val
  positive := fun i => zero_lt_one.trans_le (hQ i)
  rescale := fun _ => rfl


end RicciFlow.Book.ConeMark

/-!
# A protected ball and a whole family of volume tests in any spatial neck

All radii in the conclusion are measured in the actual neck metric scaled
by its central scalar. Its ambient manifold is allowed to be incomplete.
-/

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Book.NeckVolume

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric ThreeModel M} {ε : ℝ} {p : M}

/-- A bound for all smaller radii and all centers in a metric neighborhood. -/
def VolumeTests (g : SmoothRiemannianMetric ThreeModel M) (x : M) (a r κ : ℝ) : Prop :=
  ∀ y ∈ riemannianBallOf g x a, ∀ s : ℝ, 0 < s → s ≤ r →
    ENNReal.ofReal (κ * s ^ 3) ≤ riemannianVolumeMeasure ThreeModel M g (riemannianBallOf g y s)

omit [SigmaCompactSpace M] in
/-- In central scalar units, the whole open ball of radius m√(1−ε) stays
between the two rings with coordinates −m and m. -/
theorem normalized_ball_in_slab (N : SpatialNeck g ε p) {m : ℝ} (hm : 0 < m) (hfit : m < ε⁻¹) :
    riemannianBallOf (scaleMetric (metricScalarAt g p) N.Q_pos g) p (m * Real.sqrt (1-ε)) ⊆
      N.map '' (univ ×ˢ Icc (-m) m) := by
  have hc := N.ball_subset_image_slab hm hfit
  have hs := riemannianBallOf_scaleMetric (metricScalarAt g p) N.Q_pos g p
    (m * Real.sqrt (1-ε) / Real.sqrt (metricScalarAt g p))
  rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr N.Q_pos).ne'] at hs
  simpa only [hs] using hc

omit [SigmaCompactSpace M] in
/-- The actual closed four-ball is compact, even on an incomplete end. -/
theorem compact_normalized_four_ball (N : SpatialNeck g ε p) :
    IsCompact (riemannianClosedBallOf (scaleMetric (metricScalarAt g p) N.Q_pos g) p 4) := by
  have hfit : (6:ℝ) < ε⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ N.eps_pos]
    linarith [N.eps_small]
  have hr : 4 < 6 * Real.sqrt (1-ε) := by
    have hs := Real.sq_sqrt (show 0 ≤ 1-ε by linarith [N.eps_small])
    nlinarith [Real.sqrt_nonneg (1-ε), N.eps_small]
  apply (N.isCompact_image_slab (neg_lt_neg hfit) hfit).of_isClosed_subset
    (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
  intro x hx
  exact normalized_ball_in_slab N (by norm_num : (0:ℝ)<6) hfit
    (hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hr))

/-- One positive constant works for all spatial necks, all ambient centers
within one scalar radius, and all positive test radii at most one. -/
theorem protected_volume_of_spatial_neck :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
      [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
      {g : SmoothRiemannianMetric ThreeModel M} {ε : ℝ} {p : M} (N : SpatialNeck g ε p),
      VolumeTests (scaleMetric (metricScalarAt g p) N.Q_pos g) p 1 1 κ := by
  obtain ⟨κ,hκ,hvol⟩ := exists_pos_mul_cube_le_spatialNeck_normalized_ball_volume.{u}
  refine ⟨κ,hκ,?_⟩
  intro M _ _ _ _ _ g ε p N y hy r hr hr₁
  have hfit : (5:ℝ) < ε⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ N.eps_pos]
    linarith [N.eps_small]
  have hroot : 1 < 2 * Real.sqrt (1-ε) := by
    have hs := Real.sq_sqrt (show 0 ≤ 1-ε by linarith [N.eps_small])
    nlinarith [Real.sqrt_nonneg (1-ε), N.eps_small]
  obtain ⟨z,hz,rfl⟩ := normalized_ball_in_slab N (by norm_num : (0:ℝ)<2)
    (by linarith : (2:ℝ)<ε⁻¹) (hy.trans ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hroot))
  have habs : |z.2| ≤ 2 := abs_le.mpr hz.2
  exact hvol N z r hr hr₁ (by linarith)

end RicciFlow.Book.NeckVolume

/-!
# Moving the neck volume tests to an actual approximating manifold

On a compact four-ball, a factor of two in lengths transfers all central
small-ball volume tests through one open comparison. Smooth pointed
convergence supplies such comparisons for each fixed spatial neck.
-/

set_option autoImplicit false
noncomputable section

open Filter Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Book.NeckVolume

universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {N : Type v} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold ThreeModel ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- The new centers may be arbitrary points of the target’s ambient
quarter-ball. One chart gives the lower bound at every such center and
every radius through one half. -/
theorem transfer_on_four_ball (g : SmoothRiemannianMetric ThreeModel M)
    (h : SmoothRiemannianMetric ThreeModel N) (Φ : PartialDiffeomorph ThreeModel ThreeModel M N ∞)
    (x : M) {κ : ℝ} (V : VolumeTests g x 1 1 κ)
    (hcpt : IsCompact (riemannianClosedBallOf g x 4))
    (hdom : riemannianClosedBallOf g x 4 ⊆ Φ.source)
    (hcmp : ∀ y ∈ riemannianClosedBallOf g x 4, ∀ v : TangentSpace ThreeModel y,
      let w := mfderiv ThreeModel ThreeModel (Φ : M → N) y v
      g.inner y v v ≤ (2:ℝ)^2 * h.inner (Φ y) w w ∧
        h.inner (Φ y) w w ≤ (2:ℝ)^2 * g.inner y v v) :
    VolumeTests h (Φ x) (1/4) (1/2) (κ/512) := by
  intro z hz s hs hhalf
  have half : riemannianClosedBallOf g x (1/2) ⊆ riemannianClosedBallOf g x 4 :=
    riemannianClosedBallOf_mono g x (by norm_num)
  have cHalf := hcpt.of_isClosed_subset
    (Geometry.Metric.isClosed_riemannianClosedBallOf g x (1/2)) half
  have cap := CanonicalNeighborhood.ball_subset_image_of_metric_lower_crossModel g h Φ x
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<2) cHalf (half.trans hdom)
    (fun y hy v => (hcmp y (half hy) v).1)
  rw [show ((1/2:ℝ)/2) = 1/4 by norm_num] at cap
  obtain ⟨y,hy,rfl⟩ := cap hz
  have hy₁ : y ∈ riemannianBallOf g x 1 :=
    hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
  have inside : riemannianClosedBallOf g y 2 ⊆ riemannianClosedBallOf g x 4 :=
    riemannianClosedBallOf_subset_of_add_radius_le g (by norm_num : (0:ℝ)≤1)
      (by norm_num : (0:ℝ)≤2) (by norm_num : (1:ℝ)+2≤4)
      (riemannianClosedBallOf_mono g x (by norm_num : (1/2:ℝ)≤1) hy)
  let K := riemannianClosedBallOf g y (s/4)
  let U := riemannianBallOf g y 2
  have hU : IsOpen U :=
    isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g y) continuous_const
  have small : K ⊆ U := fun _ hw => hw.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith))
  have hU₄ : U ⊆ riemannianClosedBallOf g x 4 := fun w hw =>
    inside (show riemannianEDistOf g y w < ENNReal.ofReal 2 from hw).le
  have hK := hcpt.of_isClosed_subset (Geometry.Metric.isClosed_riemannianClosedBallOf g y (s/4))
    (small.trans hU₄)
  have Vimg := (riemannianVolumeMeasure_image_sandwich g h Φ hU (hU₄.trans hdom) hK small
    (by norm_num : (0:ℝ)<2^2) (by norm_num : (0:ℝ)<2^2)
    (fun p hp v => (hcmp p (hU₄ hp) v).1) (fun p hp v => (hcmp p (hU₄ hp) v).2)).1
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  rw [hdim,show Real.sqrt (((2:ℝ)^2)^3) = 8 by norm_num] at Vimg
  have img : Φ '' K ⊆ riemannianBallOf h (Φ y) s := by
    rintro _ ⟨w,hw,rfl⟩
    have hm := KappaSolutions.edistOf_map_le_of_metric_upper_on_ball g h Φ y w
      (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)<2) (inside.trans hdom)
      (fun p hp v => (hcmp p (inside hp) v).2) (small hw)
    refine hm.trans_lt ((mul_le_mul' le_rfl hw).trans_lt ?_)
    rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
    apply (ENNReal.ofReal_lt_ofReal_iff hs).mpr
    linarith
  have src := V y hy₁ (s/4) (by positivity) (by linarith)
  have lower := (src.trans (MeasureTheory.measure_mono (show riemannianBallOf g y (s/4) ⊆ K from
    fun w hw => (show riemannianEDistOf g y w < ENNReal.ofReal (s/4) from hw).le))).trans
    (Vimg.trans (mul_le_mul' le_rfl (MeasureTheory.measure_mono img)))
  calc ENNReal.ofReal (κ/512*s^3) = ENNReal.ofReal (1/8:ℝ) * ENNReal.ofReal (κ*(s/4)^3) := by
         rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/8)]
         congr 1
         ring
       _ ≤ ENNReal.ofReal (1/8:ℝ) * (ENNReal.ofReal (8:ℝ) *
           riemannianVolumeMeasure ThreeModel N h (riemannianBallOf h (Φ y) s)) :=
         mul_le_mul' le_rfl lower
       _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/8)]; norm_num

/-- The same volume ratio and the same centers before and after a constant
metric rescaling. Both the neighborhood and the test radii change units. -/
theorem volume_tests_scale (g : SmoothRiemannianMetric ThreeModel M) (p : M)
    {a r κ c : ℝ} (hc : 0 < c) (hκ : 0 ≤ κ) :
    VolumeTests (scaleMetric c hc g) p (Real.sqrt c*a) (Real.sqrt c*r) κ ↔
      VolumeTests g p a r κ := by
  have hroot := Real.sqrt_pos.mpr hc
  constructor
  · intro V y hy b hb hbr
    have hy' : y ∈ riemannianBallOf (scaleMetric c hc g) p (Real.sqrt c*a) := by
      rwa [riemannianBallOf_scaleMetric]
    have h := V y hy' (Real.sqrt c*b) (mul_pos hroot hb) (mul_le_mul_of_nonneg_left hbr hroot.le)
    have rule := Geometry.Measure.riemannianVolumeMeasure_ball_ge_scaleMetric_iff g c hc y b
      (ENNReal.ofReal κ)
    simp only [show Module.finrank ℝ ThreeSpace = 3 by simp [ThreeSpace]] at rule
    simpa only [ENNReal.ofReal_mul hκ, ENNReal.ofReal_pow hb.le] using
      rule.mp (by
        simpa only [ENNReal.ofReal_mul hκ, ENNReal.ofReal_pow (mul_pos hroot hb).le] using h)
  · intro V y hy b hb hbr
    rw [riemannianBallOf_scaleMetric] at hy
    let b' := b / Real.sqrt c
    have hbb' : Real.sqrt c * b' = b := mul_div_cancel₀ _ hroot.ne'
    rw [← hbb']
    have hb' : 0 < b' := div_pos hb hroot
    have hr' : b' ≤ r := (div_le_iff₀ hroot).mpr (by linarith only [hbr])
    have h := V y hy b' hb' hr'
    have rule := Geometry.Measure.riemannianVolumeMeasure_ball_ge_scaleMetric_iff g c hc y b'
      (ENNReal.ofReal κ)
    simp only [show Module.finrank ℝ ThreeSpace = 3 by simp [ThreeSpace]] at rule
    simpa only [ENNReal.ofReal_mul hκ, ENNReal.ofReal_pow (mul_pos hroot hb').le] using
      rule.mpr (by simpa only [ENNReal.ofReal_mul hκ, ENNReal.ofReal_pow hb'.le] using h)

end RicciFlow.Book.NeckVolume

/-!
# Uniform terminal volume at the images of a fixed neck mark

The chart in each original row comes only from pointed convergence. A single
eventual threshold for the fixed mark works for all test centers and radii.
-/

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Book.NeckVolume

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- In a pointed smooth limit, a genuine spatial neck implies cubic volume
bounds about every point in a physical neighborhood of its comparison image.
The length here is computed using the unscaled limit scalar at the neck. -/
theorem eventual_volume_near_fixed_neck :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (X : PointedRiemannianSeq.{u,0,0} ThreeModel) (f : ℕ → ℕ)
      (L : PointedRiemannianManifold.{u,0,0} ThreeModel)
      (F : PointedRiemannianConvergenceMaps X L f)
      (C : MetricConvergenceData F),
      (∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData F k) →
      ∀ {ε : ℝ} {p : L.M}, SpatialNeck L.metric ε p → ∀ᶠ k in atTop,
        VolumeTests (X.obj (f k)).metric (F.map k p)
          ((1/4) / Real.sqrt (metricScalarAt L.metric p))
          ((1/2) / Real.sqrt (metricScalarAt L.metric p)) κ := by
  obtain ⟨ν,hν,hV⟩ := protected_volume_of_spatial_neck.{u}
  refine ⟨ν/512,by positivity,?_⟩
  intro X f L F C hcan ε p N
  let Q := metricScalarAt L.metric p
  have hQ : 0 < Q := N.Q_pos
  let G := scaleMetric Q hQ L.metric
  let K := riemannianClosedBallOf G p 4
  have cK : IsCompact K := compact_normalized_four_ball N
  have href (k) : (C.domain k).referenceMetric = (C.domain k).limitMetric := by rw [hcan]; rfl
  obtain ⟨j,hj⟩ := KappaSolutions.exists_pointed_full_ambient_quadratic_control C href K cK (1/2)
    (by norm_num)
  filter_upwards [eventually_ge_atTop j] with k hk
  let H := scaleMetric Q hQ (X.obj (f k)).metric
  have cmp (y : L.M) (hy : y ∈ K) (v : TangentSpace ThreeModel y) :
      let w := mfderiv ThreeModel ThreeModel (F.partialDiffeomorph k : L.M → (X.obj (f k)).M) y v
      G.inner y v v ≤ (2:ℝ)^2 * H.inner (F.map k y) w w ∧
        H.inner (F.map k y) w w ≤ (2:ℝ)^2 * G.inner y v v := by
    let w := mfderiv ThreeModel ThreeModel (F.map k) y v
    let a := L.metric.inner y v v
    let b := (X.obj (f k)).metric.inner (F.map k y) w w
    have herr : |b - a| ≤ (1/2)*a := (hj k hk).2 y hy v
    have hnn : 0 ≤ a := metric_inner_self_nonneg L.metric y v
    have ha : G.inner y v v = Q * a := scaleMetric_inner Q hQ L.metric y v v
    have hb : H.inner (F.map k y) w w = Q * b :=
      scaleMetric_inner Q hQ (X.obj (f k)).metric (F.map k y) w w
    change G.inner y v v ≤ 2^2 * H.inner (F.map k y) w w ∧
      H.inner (F.map k y) w w ≤ 2^2 * G.inner y v v
    rw [ha,hb,mul_left_comm ((2:ℝ)^2) Q,mul_left_comm ((2:ℝ)^2) Q]
    obtain ⟨lo,hi⟩ := abs_le.mp herr
    constructor <;> apply mul_le_mul_of_nonneg_left _ hQ.le <;> nlinarith only [lo,hi,hnn]
  have ht := transfer_on_four_ball G H (F.partialDiffeomorph k) p (hV N) cK (hj k hk).1 cmp
  apply (volume_tests_scale (X.obj (f k)).metric (F.map k p) hQ (by positivity)).mp
  change VolumeTests H _ (Real.sqrt Q * ((1/4)/Real.sqrt Q))
    (Real.sqrt Q * ((1/2)/Real.sqrt Q)) _
  rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hQ).ne', mul_div_cancel₀ _ (Real.sqrt_pos.mpr hQ).ne']
  exact ht

end RicciFlow.Book.NeckVolume

/-!
# Choose the same rows for ambient volume and scalar comparison

Each individual neck in the limit supplies a tail of volume tests in the
approximating manifolds. A triangular selection combines all of those tails
with the scalar and distance conclusions from the punctured end argument.
-/

set_option autoImplicit false
noncomputable section

open Filter Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology RicciFlow.Book.ConeMark
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Book.NeckVolume

universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable (X : PointedRiemannianSeq.{u, 0, 0} ThreeModel) (f : ℕ → ℕ)
  (L : PointedRiemannianManifold.{u, 0, 0} ThreeModel)
  (maps : PointedRiemannianConvergenceMaps X L f)

/-- An actual first-normalized target metric, with the comparison radius
computed using the scalar at the corresponding point of the first limit. -/
def RowVolume (p : L.M) (j : ℕ) (κ : ℝ) : Prop :=
  VolumeTests (X.obj (f j)).metric (maps.map j p)
    ((1/4)/Real.sqrt (metricScalarAt L.metric p)) ((1/2)/Real.sqrt (metricScalarAt L.metric p)) κ

/-- One increasing diagonal controls the whole ambient ball comparison, the
moving scalar, and a full set of centered volume tests in each selected row. -/
theorem diagonal_with_volume (C : MetricConvergenceData maps)
    (hcan : ∀ j, C.domain j = CanonicalMetricCompactness.canonicalSourceData maps j)
    (W : TopologicalSpace.Opens L.M) (x : ℕ → W) (d : ℕ → ℝ) (hd : ∀ n, 0 < d n)
    {A κ : ℝ} (hA : 0 < A) (hQ : ∀ n, 2 ≤ metricScalarAt L.metric (x n : L.M))
    (hcpt : ∀ n, IsCompact (riemannianClosedBallOf (L.metric.restrictOpen W) (x n)
      (4 * (Real.sqrt A / 16) / Real.sqrt (metricScalarAt L.metric (x n : L.M)))))
    (hprod : Tendsto (fun n => metricScalarAt L.metric (x n : L.M) * (d n) ^ 2) atTop (𝓝 A))
    (hrow : ∀ n, ∀ᶠ j in atTop, RowVolume X f L maps (x n) j κ) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      let R := fun n => metricScalarAt (X.obj (f (k n))).metric (markMap X f L maps W (k n) (x n))
      (∀ n, RowVolume X f L maps (x n) (k n) κ) ∧
      Tendsto (fun n => R n / metricScalarAt L.metric (x n : L.M)) atTop (𝓝 1) ∧
      Tendsto (fun n => R n * (d n) ^ 2) atTop (𝓝 A) ∧
      ∀ᶠ n in atTop, NeighborhoodComparison X f L maps W (x n) (d n) (k n) n := by
  choose N hN using fun n => eventually_atTop.1 (hrow n)
  let threshold := fun j => (Finset.Iic j).sup N
  obtain ⟨ψ,hψ,hψN⟩ := exists_strictMono_ge threshold
  let C' := C.compSubseq ψ hψ
  have can' (i) : C'.domain i =
      CanonicalMetricCompactness.canonicalSourceData (maps.compSubseq ψ hψ) i := by
    change MetricSourceData.compSubseq ψ hψ i (C.domain (ψ i)) = _
    rw [hcan]
    rfl
  obtain ⟨k,hk,_,ratio,prod,geometry⟩ := diagonal_in_distance_units X (f ∘ ψ) L
    (maps.compSubseq ψ hψ) C' can' W x d hd hA hQ hcpt hprod
  refine ⟨ψ ∘ k,hψ.comp hk,fun n => hN n _ ?_,ratio,prod,?_⟩
  · exact (Finset.le_sup (f := N) (Finset.mem_Iic.mpr (hk.id_le n))).trans (hψN (k n))
  · filter_upwards [geometry] with n H
    exact ⟨H.mark_valid,H.source_valid,H.covers,H.distance⟩

end RicciFlow.Book.NeckVolume

/-!
# Noncollapse on the same original rows that carry the moving scalar

Start from the punctured end and its ray of genuine spatial necks. The
compact subballs obtained inside the end leave room for a diagonal that
also transfers volume from the necks at these same points.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal Topology

open RicciFlow.Book.ConeMark
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

namespace RicciFlow.Book.NeckVolume

universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable (X : PointedRiemannianSeq.{u, 0, 0} ThreeModel) (f : ℕ → ℕ)
  (L : PointedRiemannianManifold.{u, 0, 0} ThreeModel)
  (maps : PointedRiemannianConvergenceMaps X L f)

private local instance (L : PointedRiemannianManifold.{u, 0, 0} ThreeModel) : RegularSpace L.M := by
  let _ : EMetricSpace L.M := L.emetricSpace
  infer_instance

/-- Select a single sequence of original rows for the actual end geometry
and all the ambient volume tests supplied by its spatial necks. -/
theorem volume_from_punctured_end (conv : MetricConvergenceData maps)
    (hcanonical : ∀ i, conv.domain i = CanonicalMetricCompactness.canonicalSourceData maps i)
    (W : TopologicalSpace.Opens L.M) (γ : ℝ → L.M) {b c : ℝ} (hc : 0 < c)
    (hW : PathConnectedSpace W) :
    let _ : PathConnectedSpace W := hW
    let mW : MetricSpace W :=
      let _ : PseudoMetricSpace W := (L.metric.restrictOpen W).toPseudoMetricSpace
      MetricSpace.ofT0PseudoMetricSpace W
    let _ : MetricSpace W := mW
    let _ : PseudoMetricSpace W := mW.toPseudoMetricSpace
    let _ : UniformSpace W := mW.toPseudoMetricSpace.toUniformSpace
    let eW : PseudoEMetricSpace W :=
      @PseudoMetricSpace.toPseudoEMetricSpace W mW.toPseudoMetricSpace
    let _ : WeakPseudoEMetricSpace W := @PseudoEMetricSpace.toWeakPseudoEMetricSpace W eW
    ∀ q : UniformSpace.Completion W, ∀ a : ℝ, 0 < a →
      q ∉ range (fun y : W => (y : UniformSpace.Completion W)) →
      IsCompact (Metric.closedBall q a) →
      Metric.closedBall q a ⊆ insert q (range (fun y : W => (y : UniformSpace.Completion W))) →
      ∀ x : ℕ → W, ∀ times : ℕ → Ico (0 : ℝ) b, (∀ n, (x n : L.M) = γ (times n)) →
      Tendsto (fun n => (times n : ℝ)) atTop (𝓝 b) →
      Tendsto (fun n => (x n : UniformSpace.Completion W)) atTop (𝓝 q) →
      (∀ n, dist (x n : UniformSpace.Completion W) q = b - times n) →
      Tendsto (fun n => metricScalarAt (L.metric.restrictOpen W) (x n)) atTop atTop →
      (∀ᶠ n in atTop, c ≤ metricScalarAt (L.metric.restrictOpen W) (x n) * (b - times n) ^ 2) →
      (∃ B : ℝ, ∀ᶠ n in atTop,
        metricScalarAt (L.metric.restrictOpen W) (x n) * (b - times n) ^ 2 ≤ B) →
      (∀ᶠ n in atTop, ∃ ε, Nonempty (SpatialNeck L.metric ε (x n : L.M))) →
      ∃ (E : MarkedEnd X f L maps W γ b c) (κ : ℝ), 0 < κ ∧
        ∀ n, RowVolume X f L maps (E.marks n) (E.rows n) κ := by
  intro _ mW _ _ _ _ _ q a ha hq hK hcover x times hx reaches tends distQ high lower
    ⟨B, upper⟩ necks
  let val := fun n => metricScalarAt (L.metric.restrictOpen W) (x n) * (b - times n) ^ 2
  have both : ∀ᶠ n in atTop, val n ∈ Icc c B := lower.and upper
  obtain ⟨A, hA, φ, hφ, hval⟩ := isCompact_Icc.tendsto_subseq' both.frequently
  have hpos := hc.trans_le hA.1
  have byDistance : Tendsto (fun n => metricScalarAt (L.metric.restrictOpen W) (x (φ n)) *
      dist (x (φ n) : UniformSpace.Completion W) q ^ 2) atTop (𝓝 A) := by
    change Tendsto (fun n => metricScalarAt (L.metric.restrictOpen W) (x (φ n)) *
      (b - times (φ n)) ^ 2) atTop (𝓝 A) at hval
    simpa only [distQ] using hval
  have buffers := compact_buffers_at_moving_marks (L.metric.restrictOpen W) (fun _ _ => rfl)
    q hq ha hK hcover (x ∘ φ) (tends.comp hφ.tendsto_atTop) (high.comp hφ.tendsto_atTop) hpos
    byDistance
  have withNecks := buffers.and (hφ.tendsto_atTop.eventually necks)
  obtain ⟨N,hN⟩ := eventually_atTop.1 withNecks
  let τ := fun n : ℕ => φ (n + N)
  have tendτ : Tendsto τ atTop atTop := hφ.tendsto_atTop.comp (tendsto_add_atTop_nat N)
  have pos n : 0 < b - times (τ n) := sub_pos.mpr (times _).2.2
  have buffer n := hN (n+N) (Nat.le_add_left _ _)
  have product : Tendsto (fun n => metricScalarAt L.metric (x (τ n) : L.M) *
      (b - times (τ n)) ^ 2) atTop (𝓝 A) := by
    have hh : Tendsto (fun n => val (φ (n+N))) atTop (𝓝 A) :=
      hval.comp (tendsto_add_atTop_nat N)
    simpa only [val,Function.comp_apply, metricScalarAt_restrictOpen, τ] using hh
  obtain ⟨κ,hκ,hfixed⟩ := eventual_volume_near_fixed_neck.{u}
  have vol (n : ℕ) : ∀ᶠ j in atTop, RowVolume X f L maps (x (τ n)) j κ := by
    obtain ⟨ε,⟨neck⟩⟩ := (buffer n).2
    exact hfixed X f L maps conv hcanonical neck
  obtain ⟨k,hk,hvolume,hqr,hprod,hnb⟩ := diagonal_with_volume X f L maps conv hcanonical W
    (x ∘ τ) (fun n => b-times (τ n)) pos hpos
    (fun n => by
      simpa only [Function.comp_def, τ, metricScalarAt_restrictOpen] using (buffer n).1.1)
    (fun n => by
      simpa only [Function.comp_def, τ, metricScalarAt_restrictOpen] using (buffer n).1.2)
    product vol
  exact ⟨⟨times ∘ τ, x ∘ τ, fun n => hx (τ n), reaches.comp tendτ,
    k, hk, A, hA.1, hpos, product, hqr, hprod, hnb⟩,κ,hκ,hvolume⟩

end RicciFlow.Book.NeckVolume

/-!
# Uniform volume at the physical second blow-up scale

The spatial necks live in the first limit. The balls in this conclusion
belong to the closed terminal stages before either rescaling.
-/

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology RicciFlow.Book.ConeMark
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Book.NeckVolume

universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- Either range of the volume test may be shortened. -/
theorem volume_tests_mono {g : SmoothRiemannianMetric ThreeModel M} {p : M}
    {a r a' r' κ : ℝ} (V : VolumeTests g p a r κ) (ha : a' ≤ a) (hr : r' ≤ r) :
    VolumeTests g p a' r' κ :=
  fun y hy b hb hb' => V y (hy.trans_le (ENNReal.ofReal_le_ofReal ha)) b hb (hb'.trans hr)

variable {X : PointedRiemannianSeq.{u, 0, 0} ThreeModel} {f : ℕ → ℕ}
  {L : PointedRiemannianManifold.{u, 0, 0} ThreeModel}
  {maps : PointedRiemannianConvergenceMaps X L f}
  {W : TopologicalSpace.Opens L.M} {γ : ℝ → L.M} {b c : ℝ}

/-- In the physical metric the volume tests cover all centers within
ℓ/(8√A) and all positive test radii at most ℓ/(4√A), eventually on the
same diagonal as the pointed metric and scalar conclusions. -/
theorem physical_tests_in_distance_units (D : PhysicalSlices X)
    (E : MarkedEnd X f L maps W γ b c) {κ : ℝ} (hκ : 0 < κ)
    (V : ∀ n, RowVolume X f L maps (E.marks n) (E.rows n) κ) :
    ∀ᶠ n in atTop,
      let i := f (E.rows n)
      let ℓ := D.secondRadius i (b - E.times n)
      VolumeTests (D.metric i) (E.originalMark n)
        (ℓ/(8*Real.sqrt E.scalarLimit)) (ℓ/(4*Real.sqrt E.scalarLimit)) κ := by
  let A := E.scalarLimit
  have hA : 0 < A := E.positive
  filter_upwards [E.ray_product.eventually (eventually_gt_nhds hA),
    E.ray_product.eventually (eventually_lt_nhds (by linarith : A < 4*A))] with n hlo hhi
  let d := b - E.times n
  let i := f (E.rows n)
  let S := metricScalarAt L.metric (E.marks n : L.M)
  have hd : 0 < d := sub_pos.mpr (E.times n).2.2
  change 0 < S*d^2 at hlo
  change S*d^2 < 4*A at hhi
  have hS : 0 < S := (mul_pos_iff_of_pos_right (sq_pos_of_pos hd)).mp hlo
  have root := Real.sqrt_pos.mpr hS
  have top := Real.sqrt_pos.mpr hA
  have cap : Real.sqrt S * d ≤ 2 * Real.sqrt A := by
    apply (sq_le_sq₀ (mul_nonneg root.le hd.le) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hS.le, Real.sq_sqrt hA.le]
    linarith
  have a : d/(8*Real.sqrt A) ≤ (1/4)/Real.sqrt S := by
    apply (div_le_div_iff₀ (by positivity) root).mpr
    linarith only [cap]
  have r : d/(4*Real.sqrt A) ≤ (1/2)/Real.sqrt S := by
    apply (div_le_div_iff₀ (by positivity) root).mpr
    linarith only [cap]
  have target := volume_tests_mono (V n) a r
  change VolumeTests (X.obj i).metric (E.originalMark n) (d/(8*Real.sqrt A)) (d/(4*Real.sqrt A)) κ
    at target
  rw [D.rescale i] at target
  have hroot := Real.sqrt_pos.mpr (D.positive i)
  apply (volume_tests_scale (D.metric i) (E.originalMark n) (D.positive i) hκ.le).mp
  change VolumeTests _ _ (Real.sqrt (D.Q i) * (D.secondRadius i d / (8*Real.sqrt A)))
    (Real.sqrt (D.Q i) * (D.secondRadius i d / (4*Real.sqrt A))) κ
  simpa only [PhysicalSlices.secondRadius, ← mul_div_assoc,
    mul_div_cancel₀ _ hroot.ne'] using target

private local instance {P : OrientedThreeStage.{u}} {a T : ℝ} (A : P.ClosedSlab a T) :
    SigmaCompactSpace (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen ThreeModel
    (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen.isOpen)

/-- On a closed smooth terminal slice the regular carrier represents the
volume of every full ambient ball, as well as its points and distances. -/
theorem tests_on_entire_closed_stage {P : OrientedThreeStage.{u}} {a T : ℝ}
    (A : P.ClosedSlab a T) (z : (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen)
    {r s κ : ℝ} (V : VolumeTests (A.endpointTerminalLimitMetric P).metric z r s κ) :
    VolumeTests (A.flow.base.metric T) z.val r s κ := by
  let _ : MeasurableSpace P.Carrier := borel _
  let _ : BorelSpace P.Carrier := ⟨rfl⟩
  let U := (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen
  have full (y : P.Carrier) : y ∈ U := by
    change y ∈ (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularRegion
    rw [A.terminalRegularRegion_eq_univ P]
    exact mem_univ _
  intro y hy b hb hbs
  let y' : U := ⟨y,full y⟩
  have center : y' ∈ riemannianBallOf (A.endpointTerminalLimitMetric P).metric z r := by
    change riemannianEDistOf _ _ _ < _
    rw [A.riemannianEDistOf_endpointTerminalLimitMetric]
    exact hy
  have lower := V y' center b hb hbs
  let B := riemannianBallOf (A.flow.base.metric T) y b
  have pre : riemannianBallOf (A.endpointTerminalLimitMetric P).metric y' b =
      (Subtype.val : U → P.Carrier) ⁻¹' B := by
    ext w
    change riemannianEDistOf _ _ _ < _ ↔ riemannianEDistOf _ _ _ < _
    rw [A.riemannianEDistOf_endpointTerminalLimitMetric]
  rw [pre] at lower
  have hborel : @MeasurableSet _ (borel P.Carrier) B :=
    (isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist (A.flow.base.metric T) y)
      continuous_const).measurableSet
  have volume := Geometry.Measure.riemannianVolumeMeasure_restrictOpen_preimage_of_subset
    (A.flow.base.metric T) U hborel (fun y _ => full y)
  exact lower.trans_eq volume

end RicciFlow.Book.NeckVolume

noncomputable section

open Set Filter Topology
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff NNReal ENNReal

open GC.LongTime GC.LongTime.Ch12 RicciFlow.Book.EscapeRay

open RicciFlow.Book.NeckVolume

namespace RicciFlow.Book.ConeMark

universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

private local instance {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) :
    SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel G.terminalRegularOpen.isOpen)



/-- A finite escape limit of the actual regular observations produces one
increasing sequence of physical stages, a positive lower bound at the moving
mark in its distance units, and capture on the full closed stage. -/
theorem local_volume_from_regular_surgery_slices {P₀ : OrientedThreeStage.{u}} {g₀ : P₀.Metric}
    {Fs : GC.Interface.RawSurgery P₀ g₀} {δ : ℝ → ℝ}
    (Hp : GC.LongTime.AnalyticSurgeryProfile Fs δ) (Ctime : ℝ≥0) (hP2 : P2_O2 Hp Ctime)
    (sl : ℕ → RegularSlice Fs.observation)
    (x : ∀ i, ((sliceSlabR_O3 Fs (sl i)).restrictIncoming le_rfl (sliceSlabR_O3 Fs (sl i)).lt le_rfl).terminalRegularOpen)
    (hQ : ∀ i, 1 ≤ (sliceSlabR_O3 Fs (sl i)).flow.scalar (sl i).time (x i).val)
    (hqQ : ∀ i, (Hp.parameters.neckRadius (sl i).time ^ 2)⁻¹ ≤ (sliceSlabR_O3 Fs (sl i)).flow.scalar (sl i).time (x i).val)
    (hqlim : Tendsto (fun i => (Hp.parameters.neckRadius (sl i).time ^ 2)⁻¹ / (sliceSlabR_O3 Fs (sl i)).flow.scalar (sl i).time (x i).val) atTop (𝓝 0))
    {alpha : ℝ} (halpha : 0 < alpha) (halpha1 : alpha < 1 / 2000000)
    (heps : 13000 * (13000 * Hp.epsilon) ≤
      min (neckModelTolerance (alpha / 26000)) ((alpha / 26000) / 64))
    {rho : ℝ} (hrho : 0 < rho) (f : ℕ → ℕ) (hf : StrictMono f)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrlim : Tendsto r atTop (𝓝 rho))
    (Pl : PointedRiemannianManifold.{u, 0, 0} ThreeModel)
    (F : PointedRiemannianConvergenceMaps
      (regularSequence Fs sl x hQ) Pl f)
    (M : MetricConvergenceData F)
    (hcanonical : ∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    (hradial : ∀ z : Pl.M, riemannianEDistOf Pl.metric Pl.basepoint z < ENNReal.ofReal rho)
    (hcompact : ∀ R : ℝ, 0 ≤ R → R < rho →
      IsCompact (riemannianClosedBallOf Pl.metric Pl.basepoint R))
    (hcapture : ∀ n, riemannianClosedBallOf
      (scaleMetric ((sliceSlabR_O3 Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((sliceSlabR_O3 Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistoryR_O3 Fs (sl (f n))).stage (Fin.last (sliceHistoryR_O3 Fs (sl (f n))).eventCount))).metric)
      (x (f n)) (r n) ⊆ F.target n)
    (hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y ∈ F.source n, ∀ v : TangentSpace ThreeModel y,
      (1 - ε) * Pl.metric.inner y v v ≤
        (scaleMetric ((sliceSlabR_O3 Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val)
          (zero_lt_one.trans_le (hQ (f n)))
          ((sliceSlabR_O3 Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistoryR_O3 Fs (sl (f n))).stage (Fin.last (sliceHistoryR_O3 Fs (sl (f n))).eventCount))).metric).inner (F.map n y)
          (mfderiv ThreeModel ThreeModel (F.map n) y v)
          (mfderiv ThreeModel ThreeModel (F.map n) y v))
    (z : ∀ n, ((sliceSlabR_O3 Fs (sl (f n))).restrictIncoming le_rfl (sliceSlabR_O3 Fs (sl (f n))).lt le_rfl).terminalRegularOpen)
    (hfinite : ∀ n, riemannianEDistOf
      (scaleMetric ((sliceSlabR_O3 Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((sliceSlabR_O3 Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistoryR_O3 Fs (sl (f n))).stage (Fin.last (sliceHistoryR_O3 Fs (sl (f n))).eventCount))).metric)
      (x (f n)) (z n) ≠ ⊤)
    (hdist : Tendsto (fun n => (riemannianEDistOf
      (scaleMetric ((sliceSlabR_O3 Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((sliceSlabR_O3 Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistoryR_O3 Fs (sl (f n))).stage (Fin.last (sliceHistoryR_O3 Fs (sl (f n))).eventCount))).metric)
      (x (f n)) (z n)).toReal) atTop (𝓝 rho))
    (hhigh : Tendsto (fun n => metricScalarAt
      ((sliceSlabR_O3 Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistoryR_O3 Fs (sl (f n))).stage (Fin.last (sliceHistoryR_O3 Fs (sl (f n))).eventCount))).metric (z n) /
        (sliceSlabR_O3 Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val) atTop atTop)
    (hQlim : Tendsto (fun n => (sliceSlabR_O3 Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val) atTop atTop)
    (hlate : Tendsto (fun i => (sl i).time) atTop atTop) :
    ∃ γ : ℝ → Pl.M, γ 0 = Pl.basepoint ∧ UnitRay Pl.metric γ rho ∧
      ∃ W : TopologicalSpace.Opens Pl.M,
      ∃ E : MarkedEnd (regularSequence Fs sl x hQ) f Pl F W γ rho ((1-alpha)/alpha^2),
        ∃ κ : ℝ, 0 < κ ∧ PhysicalConclusion (regularPhysical Fs sl x hQ) (fun i => (sl i).time) E ∧
        let i := f ∘ E.rows
        let d := fun n => rho - E.times n
        let ℓ := fun n => (regularPhysical Fs sl x hQ).secondRadius (i n) (d n)
        Tendsto (fun n => (sliceSlabR_O3 Fs (sl (i n))).flow.scalar (sl (i n)).time
          (E.originalMark n).val * (ℓ n)^2) atTop (𝓝 E.scalarLimit) ∧
        (∀ᶠ n in atTop, riemannianClosedBallOf
          ((sliceSlabR_O3 Fs (sl (i n))).flow.base.metric (sl (i n)).time)
          (E.originalMark n).val (ℓ n/128) ⊆
          (fun y : W => (markMap (regularSequence Fs sl x hQ) f Pl F W (E.rows n) y).val) ''
            (riemannianClosedBallOf (Pl.metric.restrictOpen W) (E.marks n) (d n/8) ∩
              {y : W | (y : Pl.M) ∈ F.source (E.rows n)})) ∧
        ∀ᶠ n in atTop, VolumeTests ((sliceSlabR_O3 Fs (sl (i n))).flow.base.metric (sl (i n)).time)
          (E.originalMark n).val (ℓ n/(8*Real.sqrt E.scalarLimit))
          (ℓ n/(4*Real.sqrt E.scalarLimit)) κ := by
  obtain ⟨phi, hadm, hphi⟩ := slice_pinching_O3 Hp
  have h1 := escape_ray_necks_O47
    (fun i => (sliceHistoryR_O3 Fs (sl i)).stage (Fin.last (sliceHistoryR_O3 Fs (sl i)).eventCount))
    (fun i => (sliceHistoryR_O3 Fs (sl i)).time (Fin.last (sliceHistoryR_O3 Fs (sl i)).eventCount))
    (fun i => (sl i).time) (fun i => sliceSlabR_O3 Fs (sl i)) Ctime
    ⟨Hp.C2, by linarith [Hp.C2_ge_one]⟩ (fun i => (Hp.parameters.neckRadius (sl i).time ^ 2)⁻¹)
    (fun i y t ht hq => sliceSlab_derivative_O3 Hp (sl i) Ctime _ hP2 le_rfl y t ht hq)
    (fun i y t ht hq v => sliceSlab_gradient_O3 Hp (sl i) _ le_rfl y t ht hq v)
    x hQ hqQ hqlim halpha (by linarith) heps (fun i y hy => sliceSlab_canonical_O3 Hp (sl i) y hy)
    hrho f hf r hr hrlim Pl F M hcanonical hradial hcompact hcapture hlower z hfinite hdist hhigh
  dsimp only at h1
  obtain ⟨hfin, γ, hzero, hiso, hblow, t₀, ht₀, ht₀ρ, hnk⟩ := h1
  have hsec := escape_sec_nonneg_O47
    (fun i => (sliceHistoryR_O3 Fs (sl i)).stage (Fin.last (sliceHistoryR_O3 Fs (sl i)).eventCount))
    (fun i => (sliceHistoryR_O3 Fs (sl i)).time (Fin.last (sliceHistoryR_O3 Fs (sl i)).eventCount))
    (fun i => (sl i).time) (fun i => sliceSlabR_O3 Fs (sl i)) x hQ hadm
    (fun i => (hphi (sl i)).2.2) Pl F M hcanonical hQlim
  let _ : EMetricSpace Pl.M := Pl.emetricSpace
  let _ : MetricSpace Pl.M := EMetricSpace.toMetricSpace hfin
  obtain ⟨cγ, hγ, _, _, W, hW, hrest⟩ :=
    cone_end_of_ray_necks_O39 Pl.metric (fun _ _ => rfl) hsec hrho γ hiso hblow halpha halpha1
      ht₀ρ hnk

  let c := (1-alpha)/alpha^2
  have hc : 0 < c := div_pos (by linarith) (sq_pos_of_pos halpha)
  have get := volume_from_punctured_end (regularSequence Fs sl x hQ) f Pl F M hcanonical W γ
    (b := rho) hc hW
  dsimp only at hrest get
  obtain ⟨qW, a, ha, hmissing, _, hK, hcover, xW, times, hxW, ht, hqW, hdistW,
    hRW, _, ⟨B, _, hB⟩, _⟩ := hrest
  have rayId (n : ℕ) : (xW n : Pl.M) = γ (times n) := (hxW n).trans (hγ _)
  have hlower' : ∀ᶠ n in atTop, c ≤ metricScalarAt (Pl.metric.restrictOpen W) (xW n) *
      (rho - times n)^2 := by
    filter_upwards [ht.eventually (eventually_gt_nhds ht₀ρ)] with n hn
    rw [metricScalarAt_restrictOpen, rayId]
    exact (scalar_times_remaining_distance_sq Pl.metric γ hiso hblow (times n).2
      (hnk _ ⟨hn.le,(times n).2.2⟩).some).le
  have hasNecks : ∀ᶠ n in atTop, ∃ ε, Nonempty (SpatialNeck Pl.metric ε (xW n : Pl.M)) := by
    filter_upwards [ht.eventually (eventually_gt_nhds ht₀ρ)] with n hn
    rw [rayId]
    exact ⟨alpha,hnk _ ⟨hn.le,(times n).2.2⟩⟩
  obtain ⟨E,κ,hκ,rows⟩ := get qW a ha hmissing hK hcover xW times rayId ht hqW hdistW hRW hlower'
    ⟨B,by simpa only [hdistW] using hB⟩ hasNecks
  have age : ∀ᶠ n in atTop, 1 ≤ (regularPhysical Fs sl x hQ).Q (f n) * (sl (f n)).time := by
    filter_upwards [(hlate.comp hf.tendsto_atTop).eventually (eventually_ge_atTop 1)] with n hn
    exact one_le_mul_of_one_le_of_one_le (hQ _) hn
  have hphy := physical_conclusion_of_marked_end (regularPhysical Fs sl x hQ) hf
    (fun i => (sl i).time) (fun i => (sl i).positive) E zero_lt_one age
  have volumes := physical_tests_in_distance_units (regularPhysical Fs sl x hQ) E hκ rows
  refine ⟨γ, hzero, hiso, W, E, κ, hκ, hphy, ?_⟩
  dsimp only [PhysicalConclusion] at hphy
  refine ⟨hphy.2.2.1.congr (fun n => ?_), ?_, ?_⟩
  · exact congrArg₂ (· * ·)
      (actual_terminal_scalar (sliceSlabR_O3 Fs (sl (f (E.rows n)))) (E.originalMark n)) rfl
  · filter_upwards [hphy.2.2.2.2.2] with n hn
    exact entire_stage_ball_is_represented (sliceSlabR_O3 Fs (sl (f (E.rows n)))) _ _
      (E.originalMark n) _ hn
  · filter_upwards [volumes] with n hn
    exact tests_on_entire_closed_stage (sliceSlabR_O3 Fs (sl (f (E.rows n)))) (E.originalMark n) hn

end RicciFlow.Book.ConeMark

/-!
# The truncated scalar-curvature radius on a canonical slice
A scalar gradient estimate is only available above a positive threshold q.
Capping the curvature radius at its threshold value gives a globally Lipschitz
function on each component, with the sharp chain-rule constant C/2.
-/

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Book.CanonicalRadius

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]

/-- The scalar-curvature radius stopped at the threshold height q. -/
def scalarRadius (q R : ℝ) : ℝ := (Real.sqrt (max q R))⁻¹

/-- Only the scalar differential above q enters this spatial estimate. -/
def gradientAbove (g : SmoothRiemannianMetric ThreeModel M) (q C : ℝ) : Prop :=
  ∀ z, q < metricScalarAt g z → ∀ v : TangentSpace ThreeModel z,
    |(show ℝ from mfderiv ThreeModel 𝓘(ℝ, ℝ) (metricScalarAt g) z v)| ≤
      C * metricScalarAt g z * Real.sqrt (metricScalarAt g z) * Real.sqrt (g.inner z v v)

private theorem radius_one_side (g : SmoothRiemannianMetric ThreeModel M) {q C l r : ℝ}
    (hq : 0 < q) (hC : 0 ≤ C) (hgrad : gradientAbove g q C) (hl : q < l)
    {x y : M} (hr : 0 ≤ r) (hxy : y ∈ riemannianClosedBallOf g x r) :
    scalarRadius l (metricScalarAt g y) - scalarRadius l (metricScalarAt g x) ≤ C / 2 * r := by
  let m := max l (metricScalarAt g y)
  have hm : 0 < m := (hq.trans hl).trans_le (le_max_left _ _)
  by_cases hx : m ≤ metricScalarAt g x
  · have hx' : l ≤ metricScalarAt g x := (le_max_left _ _).trans hx
    unfold scalarRadius
    rw [max_eq_right hx']
    -- The path-length lemma uses only one metric in its metric-family bundle.
    let family : SolutionOn (I := ThreeModel) (M := M) (RealTimeInterval.univ 0) := ⟨⟨fun _ => g⟩⟩
    exact inv_sqrt_sub_inv_sqrt_scalar_le_of_threshold_gradient_bound family (s := 0)
      hC (hl.trans_le (le_max_left _ _)) hgrad hx (le_max_right _ _) hr hxy
  · have hmax : max l (metricScalarAt g x) ≤ m :=
      max_le (le_max_left _ _) (le_of_not_ge hx)
    have hpos : 0 < max l (metricScalarAt g x) := (hq.trans hl).trans_le (le_max_left _ _)
    have hcomp := inv_anti₀ (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt hmax)
    dsimp only [scalarRadius]
    exact (sub_nonpos.mpr hcomp).trans (mul_nonneg (by positivity) hr)

/-- The exact threshold is allowed, including points at which R = q.
The gradient bound is needed only on the open set where R exceeds q. -/
theorem truncated_radius_lipschitz (g : SmoothRiemannianMetric ThreeModel M) {q C r : ℝ}
    (hq : 0 < q) (hC : 0 ≤ C) (hgrad : gradientAbove g q C)
    {x y : M} (hr : 0 ≤ r) (hxy : y ∈ riemannianClosedBallOf g x r) :
    |scalarRadius q (metricScalarAt g y) - scalarRadius q (metricScalarAt g x)| ≤ C / 2 * r := by
  have hyx : x ∈ riemannianClosedBallOf g y r := by
    change riemannianEDistOf g y x ≤ ENNReal.ofReal r
    rw [riemannianEDistOf_comm]
    exact hxy
  have hcontinuity (R : ℝ) : ContinuousAt (fun l => scalarRadius l R) q := by
    apply ContinuousAt.inv₀
    · exact (continuousAt_id.max continuousAt_const).sqrt
    · exact (Real.sqrt_pos.mpr (hq.trans_le (le_max_left _ _))).ne'
  have hlim := ((hcontinuity (metricScalarAt g y)).sub (hcontinuity (metricScalarAt g x))).abs
  apply le_of_tendsto (hlim.tendsto.mono_left (show 𝓝[>] q ≤ 𝓝 q from nhdsWithin_le_nhds))
  filter_upwards [self_mem_nhdsWithin] with l hl
  change |scalarRadius l (metricScalarAt g y) - scalarRadius l (metricScalarAt g x)| ≤ C / 2 * r
  exact abs_le.mpr ⟨by linarith [radius_one_side g hq hC hgrad hl hr hyx],
    radius_one_side g hq hC hgrad hl hr hxy⟩


private theorem compare_heights {A B k K : ℝ} (hA : 0 < A) (hB : 0 < B) (hk : 0 < k)
    (hK : 0 < K) (hlower : k / Real.sqrt A ≤ 1 / Real.sqrt B)
    (hupper : 1 / Real.sqrt B ≤ K / Real.sqrt A) : A / K ^ 2 ≤ B ∧ B ≤ A / k ^ 2 := by
  have ha := Real.sqrt_pos.mpr hA
  have hb := Real.sqrt_pos.mpr hB
  have hs := (div_le_div_iff₀ ha hb).mp hlower
  have hl := (div_le_div_iff₀ hb ha).mp hupper
  rw [one_mul] at hs hl
  have hsmall := pow_le_pow_left₀ (mul_nonneg hk.le hb.le) hs 2
  have hlarge := pow_le_pow_left₀ ha.le hl 2
  rw [mul_pow, Real.sq_sqrt hB.le, Real.sq_sqrt hA.le] at hsmall
  rw [mul_pow, Real.sq_sqrt hB.le, Real.sq_sqrt hA.le] at hlarge
  constructor
  · exact (div_le_iff₀ (sq_pos_of_pos hK)).mpr (by linarith)
  · exact (le_div_iff₀ (sq_pos_of_pos hk)).mpr (by linarith)

/-- A known fraction of the scalar radius buys two-sided control of the
curvature height. All scalar curvatures in the conclusion are truncated at q;
thus the statement also holds when the untruncated scalar changes sign. -/
theorem height_comparison_on_ball (g : SmoothRiemannianMetric ThreeModel M) {q C r η : ℝ}
    (hq : 0 < q) (hC : 0 ≤ C) (hgrad : gradientAbove g q C)
    {x y : M} (hr : 0 ≤ r) (hxy : y ∈ riemannianClosedBallOf g x r)
    (hη : 0 ≤ η) (hη1 : η < 1) (hbudget : C / 2 * r ≤ η * scalarRadius q (metricScalarAt g x)) :
    max q (metricScalarAt g x) / (1 + η)^2 ≤ max q (metricScalarAt g y) ∧
      max q (metricScalarAt g y) ≤ max q (metricScalarAt g x) / (1 - η)^2 := by
  let A := max q (metricScalarAt g x)
  let B := max q (metricScalarAt g y)
  have hA : 0 < A := hq.trans_le (le_max_left _ _)
  have hB : 0 < B := hq.trans_le (le_max_left _ _)
  have h := abs_le.mp (truncated_radius_lipschitz g hq hC hgrad hr hxy)
  change C / 2 * r ≤ η * (Real.sqrt A)⁻¹ at hbudget
  change -(C / 2 * r) ≤ (Real.sqrt B)⁻¹ - (Real.sqrt A)⁻¹ ∧
    (Real.sqrt B)⁻¹ - (Real.sqrt A)⁻¹ ≤ C / 2 * r at h
  apply compare_heights hA hB (by linarith : 0 < 1 - η) (by linarith : 0 < 1 + η)
  · rw [div_eq_mul_inv, one_div]
    nlinarith [h.1]
  · rw [one_div, div_eq_mul_inv]
    nlinarith [h.2]

/-- A point with scalar Q > 9q/4 has a genuine high-curvature core:
within distance 1/(C √Q), the untruncated scalar lies between 4Q/9 and 4Q. -/
theorem high_curvature_core (g : SmoothRiemannianMetric ThreeModel M) {q C : ℝ}
    (hq : 0 < q) (hC : 0 < C) (hgrad : gradientAbove g q C)
    {x y : M} (hhigh : 9 * q / 4 < metricScalarAt g x)
    (hxy : y ∈ riemannianClosedBallOf g x (1 / (C * Real.sqrt (metricScalarAt g x)))) :
    4 * metricScalarAt g x / 9 ≤ metricScalarAt g y ∧
      metricScalarAt g y ≤ 4 * metricScalarAt g x := by
  let Q := metricScalarAt g x
  have hQ : 0 < Q := by dsimp only [Q]; linarith
  have hxmax : max q Q = Q := max_eq_right (by dsimp only [Q]; linarith)
  have hsQ := Real.sqrt_pos.mpr hQ
  have hr : 0 ≤ 1 / (C * Real.sqrt Q) := by positivity
  have hbudget : C / 2 * (1 / (C * Real.sqrt Q)) ≤ (1 / 2) * scalarRadius q Q := by
    rw [scalarRadius, hxmax]
    apply le_of_eq
    field_simp [hC.ne', hsQ.ne']
  have h := height_comparison_on_ball g hq hC.le hgrad hr hxy
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num) hbudget
  change max q Q / (1 + 1 / 2)^2 ≤ max q (metricScalarAt g y) ∧
    max q (metricScalarAt g y) ≤ max q Q / (1 - 1 / 2)^2 at h
  rw [hxmax] at h
  have hl : 4 * Q / 9 ≤ max q (metricScalarAt g y) := by
    convert h.1 using 1
    ring
  have hu : max q (metricScalarAt g y) ≤ 4 * Q := by
    convert h.2 using 1
    ring
  have hlow : q < 4 * Q / 9 := by dsimp only [Q]; linarith
  have hy : q < metricScalarAt g y := (lt_max_iff.mp (hlow.trans_le hl)).resolve_left (lt_irrefl _)
  rw [max_eq_right hy.le] at hl hu
  exact ⟨hl,hu⟩



end RicciFlow.Book.CanonicalRadius

/-!
# Curvature on the first rescaled ball
In three dimensions, a lower curvature-operator bound and an upper scalar
bound control the full curvature tensor on the normalized slice.
-/

set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

namespace RicciFlow.Book.CanonicalRadius

/-- On the first normalized ball the scalar is at most 16 and every curvature
eigenvalue is at least −1/2. The largest is at most 9; consequently the norm of
the full four-tensor is at most 18√3 in these same units. -/
theorem norm_bound_on_normalized_seed {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] (g : SmoothRiemannianMetric ThreeModel M) (x : M)
    (hscalar : metricScalarAt g x ≤ 16)
    (hop : curvatureOperatorLowerBoundAt g x (metricAlgebraicCurvatureTensorAt g x) (1 / 2)) :
    Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤ 18 * Real.sqrt 3 := by
  let : IsManifold ThreeModel 1 M := IsManifold.of_le (n := ∞) (by decide)
  let S : SolutionOn (I := ThreeModel) (M := M) (RealTimeInterval.univ 0) := ⟨⟨fun _ => g⟩⟩
  obtain ⟨basis,horth⟩ := exists_orthonormalBasisAt g x
    (show Module.finrank ℝ ThreeSpace = 3 by simp)
  let A := metricAlgebraicCurvatureTensorAt g x
  let eigen := orderedSectionalCurvaturesAt x basis A
  have hmin : -(eigen 2) ≤ 1 / 2 :=
    (curvatureOperatorLowerBoundAt_iff_neg_sectionalMin_le g basis horth).mp hop
  have hanti : Antitone eigen := orderedSectionalCurvaturesAt_antitone x basis A
  have hlo (i : Fin 3) : -(1/2 : ℝ) ≤ eigen i := by
    have hle : i ≤ (2 : Fin 3) := by fin_cases i <;> decide
    linarith only [hmin, hanti hle]
  have hsum := scalar_eq_two_mul_sum_orderedSectionalCurvaturesAt S (t := 0) basis horth
  change metricScalarAt g x = 2 * ∑ i : Fin 3, eigen i at hsum
  rw [Fin.sum_univ_three] at hsum
  have hbounds (i : Fin 3) : |eigen i| ≤ 9 := by
    exact abs_le.mpr ⟨by linarith only [hlo i],
      by linarith only [hanti (Fin.zero_le i),hlo 1,hlo 2,hsum,hscalar]⟩
  have estimate := sqrt_normSq0S_le_of_abs_orderedSectionalCurvaturesAt_le
    g x basis horth A hbounds
  exact estimate.trans_eq (by ring)

end RicciFlow.Book.CanonicalRadius

/-!
# Hamilton–Ivey pinching below the square-root-time scale
The logarithmic Hamilton–Ivey inequality gives an explicit threshold on the
rescaled age of a three-dimensional Ricci flow. Its negative curvature then
has an arbitrarily small lower bound in curvature units wherever the rescaled
scalar curvature is bounded above.
-/

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

namespace RicciFlow.Book.LatePinching

universe u

/-- A sufficient age, in the units of the rescaled metric, for the negative
part of the doubled least eigenvalue to be smaller than ε. -/
def ageThreshold (B ε : ℝ) : ℝ := Real.exp (4+B/ε)/ε

/-- The quantitative logarithmic argument concerns the actual fixed
Hamilton–Ivey region, with the convention that ν is twice the least curvature
operator eigenvalue. Once its rescaled age is large, -ν < ε. -/
theorem negative_eigenvalue_below_of_age {a R ν B ε : ℝ}
    (hB : 0 ≤ B) (hε : 0 < ε) (hold : ageThreshold B ε ≤ a)
    (hpin : (R, ν) ∈ fixedHamiltonIveyRegion a) (hscalar : R ≤ B) :
    -ν < ε := by
  by_contra! hneg
  have harg := (div_le_iff₀ hε).mp hold
  have ha : 0 < a := (div_pos (Real.exp_pos _) hε).trans_le hold
  have hpos : 0 < -ν := hε.trans_le hneg
  have hlog : 4+B/ε ≤ Real.log (a*(-ν)) :=
    (Real.le_log_iff_exp_le (mul_pos ha hpos)).mpr
      (harg.trans (mul_le_mul_of_nonneg_left hneg ha.le))
  have hbar : (-ν)*(Real.log (a*(-ν))-3) ≤ R := by
    rcases hpin with hn | hbar
    · linarith
    · exact hbar
  have hprod : ε*(1+B/ε) ≤ (-ν)*(Real.log (a*(-ν))-3) :=
    mul_le_mul hneg (by linarith) (by positivity) hpos.le
  have hid : ε*(1+B/ε) = ε+B := by field_simp
  linarith

/-- Metric scaling multiplies the age in the fixed Hamilton–Ivey region by the
same factor and divides both the scalar and the doubled eigenvalue by it. -/
theorem fixed_region_scaled {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] (g : SmoothRiemannianMetric ThreeModel M)
    (x : M) (a Q : ℝ) (hQ : 0 < Q) (h : InFixedHamiltonIveyRegion g a x) :
    InFixedHamiltonIveyRegion (scaleMetric Q hQ g) (Q * a) x := by
  rw [inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion] at h ⊢
  rw [metricScalarAt_scaleMetric,
    DifferentialGeometry.Geometry.Curvature.leastCurvatureOperatorEigenvalueAt_scaleMetric]
  rw [← mul_div_assoc]
  simpa only [div_eq_mul_inv, mul_comm Q⁻¹] using
    (mem_fixedHamiltonIveyRegion_scale_iff hQ a _ _).mpr h

/-- An explicit lower bound on every two-plane, and on the whole curvature
operator, in the normalized metric. The scalar upper bound is measured in that
same metric. This applies to a metric ball point by point with uniform B. -/
theorem scaled_operator_and_sectional_lower {M : Type*} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] (g : SmoothRiemannianMetric ThreeModel M)
    (x : M) {a Q B ε : ℝ} (hQ : 0 < Q) (hB : 0 ≤ B) (hε : 0 < ε)
    (hold : ageThreshold B ε ≤ Q * a) (hpin : InFixedHamiltonIveyRegion g a x)
    (hR : metricScalarAt (scaleMetric Q hQ g) x ≤ B) :
    let G := scaleMetric Q hQ g
    curvatureOperatorLowerBoundAt G x (metricAlgebraicCurvatureTensorAt G x) (ε/2) ∧
      SectionalBoundedBelowAt G x (-(ε/2)) := by
  intro G
  have pin := fixed_region_scaled g x a Q hQ hpin
  have hp := (inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion G (Q * a) x).mp pin
  have hneg := negative_eigenvalue_below_of_age hB hε hold hp hR
  obtain ⟨basis,horth⟩ := exists_orthonormalBasisAt G x
    (show Module.finrank ℝ ThreeSpace = 3 by simp)
  have hop : curvatureOperatorLowerBoundAt G x (metricAlgebraicCurvatureTensorAt G x) (ε/2) :=
    (curvatureOperatorLowerBoundAt_iff_neg_leastCurvatureOperatorEigenvalueAt_le basis horth).mpr
      (by linarith only [hneg])
  exact ⟨hop, sectionalBoundedBelowAt_of_curvatureOperatorLowerBoundAt G x hop⟩


end RicciFlow.Book.LatePinching

/-!
# The physical injectivity radius at a moving terminal mark

All balls and the exponential map here use the original complete metric.
The positive test radius is shared by every center in the inner ball.
-/

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor0SBundle
open RicciFlow.Book.CanonicalRadius RicciFlow.Book.LatePinching RicciFlow.Book.NeckVolume
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Book.NeckInjectivity

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]

/-- On the physical scalar-controlled ball the full curvature norm is at most
32 times the scalar at its mark, once the normalized Hamilton–Ivey age is large. -/
theorem curvature_on_marked_ball (g : SmoothRiemannianMetric ThreeModel M) (z : M)
    {q C a : ℝ} (hq : 0 < q) (hC : 0 < C) (grad : gradientAbove g q C)
    (high : 9 * q / 4 < metricScalarAt g z)
    (old : ageThreshold 4 1 ≤ metricScalarAt g z * a)
    (pin : ∀ y, InFixedHamiltonIveyRegion g a y)
    {y : M} (hy : y ∈ riemannianClosedBallOf g z (1 / (C * Real.sqrt (metricScalarAt g z)))) :
    Real.sqrt (normSq0S g y 4 (metricRm04At g y)) ≤ 32 * metricScalarAt g z := by
  let P := metricScalarAt g z
  have hP : 0 < P := by dsimp only [P]; linarith
  let g' := scaleMetric P hP g
  have scalar : metricScalarAt g' y ≤ 4 := by
    rw [show g' = scaleMetric P hP g from rfl, metricScalarAt_scaleMetric]
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ hP).mpr (high_curvature_core g hq hC grad high hy).2
  have bound := (scaled_operator_and_sectional_lower g y hP (by norm_num : (0 : ℝ) ≤ 4)
    zero_lt_one old (pin y) scalar).1
  have hnorm := norm_bound_on_normalized_seed g' y (by linarith) bound
  have sqrt3 : Real.sqrt 3 ≤ 16 / 9 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have scaled : curvDerivNorm 0 g' y ≤ 32 := hnorm.trans (by linarith)
  change curvDerivNorm 0 g y ≤ 32 * P
  dsimp only [g'] at scaled
  rw [curvDerivNorm_scaleMetric, pow_zero, mul_one] at scaled
  exact (div_le_iff₀ hP).mp scaled

variable [SigmaCompactSpace M]

/-- A closed stage is metrically complete for its actual terminal metric. -/
theorem complete_closed_metric [CompactSpace M] (g : SmoothRiemannianMetric ThreeModel M) :
    DifferentialGeometry.RiemannianMetricComplete g := by
  constructor
  infer_instance

variable [T2Space (TangentBundle ThreeModel M)]

/-- The intrinsic radius uses the tangent norm of g, independently of chart
coordinates. Injectivity of the actual exponential map on that ball bounds its radius. -/
theorem intrinsic_radius_of_exp (g : SmoothRiemannianMetric ThreeModel M)
    (complete : RiemannianMetricComplete g) (x : M) {r : ℝ} (hr : 0 < r)
    (inj : Set.InjOn (Exponential.expMap g x) {v | Real.sqrt (g.inner x v v) < r}) :
    ENNReal.ofReal r ≤ intrinsicInjectivityRadiusOf g complete x := by
  let X : PointedRiemannianManifold ThreeModel :=
    { M := M, topology := inferInstance, charted := inferInstance, smooth := inferInstance,
      t2 := inferInstance, sigmaCompact := inferInstance, t2TangentBundle := inferInstance,
      metric := g, basepoint := x }
  exact (hasInjRadiusAt_of_expMap_injOn X x hr inj).2 complete.complete

/-- A single constant works for all complete three-metrics and all inner
centers with these data. The neighboring full test ball is controlled by the
gradient and pinching at the mark, and its volume comes from the preceding estimate. -/
theorem intrinsic_radius_on_neighbors {κ : ℝ} (hκ : 0 < κ) :
    ∃ ι : ℝ, 0 < ι ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
        [T2Space (TangentBundle ThreeModel M)]
        (g : SmoothRiemannianMetric ThreeModel M) (complete : RiemannianMetricComplete g)
        (z : M) {q C a r : ℝ}, 0 < q → 0 < C → 0 < r →
        gradientAbove g q C → 9 * q / 4 < metricScalarAt g z →
        ageThreshold 4 1 ≤ metricScalarAt g z * a →
        (∀ y, InFixedHamiltonIveyRegion g a y) →
        r + r ≤ 1 / (C * Real.sqrt (metricScalarAt g z)) →
        r ^ 2 * (32 * metricScalarAt g z) ≤ 1 → VolumeTests g z r r κ →
        ∀ w ∈ riemannianBallOf g z r,
          ENNReal.ofReal (ι * r) ≤ intrinsicInjectivityRadiusOf g complete w := by
  obtain ⟨ι,hι,inject⟩ := local_metric_injectivity.{u} (I := ThreeModel) hκ
  refine ⟨ι,hι,?_⟩
  intro M _ _ _ _ _ _ g complete z q C a r hq hC hr grad high old pin buffer unit vol w hw
  have control : ∀ y ∈ riemannianBallOf g w r,
      r ^ 4 * normSq0S g y 4 (metricRm04At g y) ≤ 1 := by
    intro y hy
    have hx : w ∈ riemannianClosedBallOf g z r :=
      (show riemannianEDistOf g z w < ENNReal.ofReal r from hw).le
    have hwy : y ∈ riemannianClosedBallOf g w r :=
      (show riemannianEDistOf g w y < ENNReal.ofReal r from hy).le
    have inside := riemannianClosedBallOf_subset_of_add_radius_le g hr.le hr.le buffer hx hwy
    have upper := curvature_on_marked_ball g z hq hC grad high old pin inside
    let N := normSq0S g y 4 (metricRm04At g y)
    have hs : r ^ 2 * Real.sqrt N ≤ 1 :=
      (mul_le_mul_of_nonneg_left upper (sq_nonneg r)).trans unit
    have hs2 := pow_le_pow_left₀ (mul_nonneg (sq_nonneg r) (Real.sqrt_nonneg N)) hs 2
    rw [mul_pow, Real.sq_sqrt (normSq0S_nonneg g y 4 _),one_pow] at hs2
    convert hs2 using 1
    ring
  have volume := vol w hw r hr le_rfl
  apply intrinsic_radius_of_exp g complete w (mul_pos hι hr)
  apply inject M g complete w r hr control
  simpa only [show Module.finrank ℝ ThreeSpace = 3 by simp] using volume

end RicciFlow.Book.NeckInjectivity

/-!
# A common radius in distance-to-end units

Choose the test radius as a fixed multiple of the physical distance scale.
The mark’s scalar-height comparison supplies every size condition.
-/

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open RicciFlow.Book.CanonicalRadius RicciFlow.Book.LatePinching RicciFlow.Book.NeckVolume
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Book.NeckInjectivity

universe u

/-- The radius multiplying the endpoint distance works for both the
curvature-controlled neighboring balls and the earlier physical volume tests. -/
theorem endpoint_radius_bounds {A C ℓ P : ℝ} (hA : 0 < A) (hC : 1 ≤ C) (hℓ : 0 < ℓ)
    (hP : 0 < P) (scale : P * ℓ ^ 2 ≤ 4 * A) :
    let r := ℓ / (64 * C * Real.sqrt A)
    0 < r ∧ r ≤ ℓ / (8 * Real.sqrt A) ∧ r ≤ ℓ / (4 * Real.sqrt A) ∧
      r + r ≤ 1 / (C * Real.sqrt P) ∧ r ^ 2 * (32 * P) ≤ 1 := by
  intro r
  have cpos : 0 < C := zero_lt_one.trans_le hC
  have ar := Real.sqrt_pos.mpr hA
  have pr := Real.sqrt_pos.mpr hP
  have rs : 0 < r := by dsimp only [r]; positivity
  have scale' : Real.sqrt P * ℓ ≤ 2 * Real.sqrt A := by
    have h := Real.sqrt_le_sqrt scale
    rw [Real.sqrt_mul hP.le,Real.sqrt_sq hℓ.le, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)] at h
    norm_num at h
    exact h
  have small : r * Real.sqrt P ≤ 1 / (32 * C) := by
    dsimp only [r]
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right scale' (by positivity : 0 ≤ 32 * C)]
  have small' : r * Real.sqrt P ≤ 1 / 32 :=
    small.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have sq := pow_le_pow_left₀ (mul_nonneg rs.le pr.le) small' 2
  rw [mul_pow,Real.sq_sqrt hP.le] at sq
  refine ⟨rs,?_,?_,?_,by linarith⟩
  · apply div_le_div_of_nonneg_left hℓ.le (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) ar.le
  · apply div_le_div_of_nonneg_left hℓ.le (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) ar.le
  · apply (le_div_iff₀ (mul_pos cpos pr)).mpr
    have h := (le_div_iff₀ (by positivity : 0 < 32 * C)).mp small
    nlinarith only [h]

/-- A positive limit of height times squared distance forces height to infinity
as that distance tends to zero from the right. -/
theorem height_tends_to_infinity {S d : ℕ → ℝ} {A : ℝ} (hA : 0 < A)
    (hd : ∀ n, 0 < d n) (hd0 : Tendsto d atTop (𝓝 0))
    (prod : Tendsto (fun n => S n * (d n) ^ 2) atTop (𝓝 A)) : Tendsto S atTop atTop := by
  have sq : Tendsto (fun n => (d n) ^ 2) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hd0.pow 2,
      Eventually.of_forall (fun n => sq_pos_of_pos (hd n))⟩
  have grow := prod.pos_mul_atTop hA (tendsto_inv_nhdsGT_zero.comp sq)
  exact grow.congr (fun n => by
    change S n * (d n) ^ 2 * ((d n) ^ 2)⁻¹ = S n
    field_simp [(hd n).ne'])

end RicciFlow.Book.NeckInjectivity

noncomputable section

open Set Filter Topology
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff NNReal ENNReal

open GC.LongTime GC.LongTime.Ch12 RicciFlow.Book.EscapeRay

open RicciFlow.Book.NeckVolume RicciFlow.Book.NeckInjectivity RicciFlow.Book.LatePinching
open RicciFlow.Book.CanonicalRadius

namespace RicciFlow.Book.ConeMark

universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

private local instance {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) :
    SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel G.terminalRegularOpen.isOpen)




/-- On the same actual terminal stages and moving marks as the volume estimate,
the full intrinsic injectivity radius is uniformly positive in endpoint units. -/
theorem intrinsic_radius_from_regular_surgery_slices {P₀ : OrientedThreeStage.{u}} {g₀ : P₀.Metric}
    {Fs : GC.Interface.RawSurgery P₀ g₀} {δ : ℝ → ℝ}
    (Hp : GC.LongTime.AnalyticSurgeryProfile Fs δ) (Ctime : ℝ≥0) (hP2 : P2_O2 Hp Ctime)
    (sl : ℕ → RegularSlice Fs.observation)
    (x : ∀ i, ((sliceSlabR_O3 Fs (sl i)).restrictIncoming le_rfl (sliceSlabR_O3 Fs (sl i)).lt le_rfl).terminalRegularOpen)
    (hQ : ∀ i, 1 ≤ (sliceSlabR_O3 Fs (sl i)).flow.scalar (sl i).time (x i).val)
    (hqQ : ∀ i, (Hp.parameters.neckRadius (sl i).time ^ 2)⁻¹ ≤ (sliceSlabR_O3 Fs (sl i)).flow.scalar (sl i).time (x i).val)
    (hqlim : Tendsto (fun i => (Hp.parameters.neckRadius (sl i).time ^ 2)⁻¹ / (sliceSlabR_O3 Fs (sl i)).flow.scalar (sl i).time (x i).val) atTop (𝓝 0))
    {alpha : ℝ} (halpha : 0 < alpha) (halpha1 : alpha < 1 / 2000000)
    (heps : 13000 * (13000 * Hp.epsilon) ≤
      min (neckModelTolerance (alpha / 26000)) ((alpha / 26000) / 64))
    {rho : ℝ} (hrho : 0 < rho) (f : ℕ → ℕ) (hf : StrictMono f)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrlim : Tendsto r atTop (𝓝 rho))
    (Pl : PointedRiemannianManifold.{u, 0, 0} ThreeModel)
    (F : PointedRiemannianConvergenceMaps
      (regularSequence Fs sl x hQ) Pl f)
    (M : MetricConvergenceData F)
    (hcanonical : ∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    (hradial : ∀ z : Pl.M, riemannianEDistOf Pl.metric Pl.basepoint z < ENNReal.ofReal rho)
    (hcompact : ∀ R : ℝ, 0 ≤ R → R < rho →
      IsCompact (riemannianClosedBallOf Pl.metric Pl.basepoint R))
    (hcapture : ∀ n, riemannianClosedBallOf
      (scaleMetric ((sliceSlabR_O3 Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((sliceSlabR_O3 Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistoryR_O3 Fs (sl (f n))).stage (Fin.last (sliceHistoryR_O3 Fs (sl (f n))).eventCount))).metric)
      (x (f n)) (r n) ⊆ F.target n)
    (hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y ∈ F.source n, ∀ v : TangentSpace ThreeModel y,
      (1 - ε) * Pl.metric.inner y v v ≤
        (scaleMetric ((sliceSlabR_O3 Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val)
          (zero_lt_one.trans_le (hQ (f n)))
          ((sliceSlabR_O3 Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistoryR_O3 Fs (sl (f n))).stage (Fin.last (sliceHistoryR_O3 Fs (sl (f n))).eventCount))).metric).inner (F.map n y)
          (mfderiv ThreeModel ThreeModel (F.map n) y v)
          (mfderiv ThreeModel ThreeModel (F.map n) y v))
    (z : ∀ n, ((sliceSlabR_O3 Fs (sl (f n))).restrictIncoming le_rfl (sliceSlabR_O3 Fs (sl (f n))).lt le_rfl).terminalRegularOpen)
    (hfinite : ∀ n, riemannianEDistOf
      (scaleMetric ((sliceSlabR_O3 Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((sliceSlabR_O3 Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistoryR_O3 Fs (sl (f n))).stage (Fin.last (sliceHistoryR_O3 Fs (sl (f n))).eventCount))).metric)
      (x (f n)) (z n) ≠ ⊤)
    (hdist : Tendsto (fun n => (riemannianEDistOf
      (scaleMetric ((sliceSlabR_O3 Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((sliceSlabR_O3 Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistoryR_O3 Fs (sl (f n))).stage (Fin.last (sliceHistoryR_O3 Fs (sl (f n))).eventCount))).metric)
      (x (f n)) (z n)).toReal) atTop (𝓝 rho))
    (hhigh : Tendsto (fun n => metricScalarAt
      ((sliceSlabR_O3 Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistoryR_O3 Fs (sl (f n))).stage (Fin.last (sliceHistoryR_O3 Fs (sl (f n))).eventCount))).metric (z n) /
        (sliceSlabR_O3 Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val) atTop atTop)
    (hQlim : Tendsto (fun n => (sliceSlabR_O3 Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val) atTop atTop)
    (hlate : Tendsto (fun i => (sl i).time) atTop atTop) :
    ∃ γ : ℝ → Pl.M, γ 0 = Pl.basepoint ∧ UnitRay Pl.metric γ rho ∧
      ∃ W : TopologicalSpace.Opens Pl.M,
      ∃ E : MarkedEnd (regularSequence Fs sl x hQ) f Pl F W γ rho ((1-alpha)/alpha^2),
        ∃ κ : ℝ, 0 < κ ∧ ∃ ι : ℝ, 0 < ι ∧ PhysicalConclusion (regularPhysical Fs sl x hQ) (fun i => (sl i).time) E ∧
        let i := f ∘ E.rows
        let d := fun n => rho - E.times n
        let ℓ := fun n => (regularPhysical Fs sl x hQ).secondRadius (i n) (d n)
        Tendsto (fun n => (sliceSlabR_O3 Fs (sl (i n))).flow.scalar (sl (i n)).time
          (E.originalMark n).val * (ℓ n)^2) atTop (𝓝 E.scalarLimit) ∧
        (∀ᶠ n in atTop, riemannianClosedBallOf
          ((sliceSlabR_O3 Fs (sl (i n))).flow.base.metric (sl (i n)).time)
          (E.originalMark n).val (ℓ n/128) ⊆
          (fun y : W => (markMap (regularSequence Fs sl x hQ) f Pl F W (E.rows n) y).val) ''
            (riemannianClosedBallOf (Pl.metric.restrictOpen W) (E.marks n) (d n/8) ∩
              {y : W | (y : Pl.M) ∈ F.source (E.rows n)})) ∧
        (∀ᶠ n in atTop, VolumeTests ((sliceSlabR_O3 Fs (sl (i n))).flow.base.metric (sl (i n)).time)
          (E.originalMark n).val (ℓ n/(8*Real.sqrt E.scalarLimit))
          (ℓ n/(4*Real.sqrt E.scalarLimit)) κ) ∧
        ∀ᶠ n in atTop, let g := (sliceSlabR_O3 Fs (sl (i n))).flow.base.metric (sl (i n)).time
          let r := ℓ n / (64 * Hp.C2 * Real.sqrt E.scalarLimit)
          ∀ w ∈ riemannianBallOf g (E.originalMark n).val r,
            ENNReal.ofReal (ι * r) ≤ intrinsicInjectivityRadiusOf g (complete_closed_metric g) w := by
  obtain ⟨γ,hzero,hray,W,E,κ,hκ,physical,product,capture,volumes⟩ :=
    local_volume_from_regular_surgery_slices Hp Ctime hP2 sl x hQ hqQ hqlim halpha halpha1 heps
      hrho f hf r hr hrlim Pl F M hcanonical hradial hcompact hcapture hlower z hfinite hdist hhigh
      hQlim hlate
  let D := regularPhysical Fs sl x hQ
  let i := f ∘ E.rows
  let d := fun n => rho - E.times n
  let ℓ := fun n => D.secondRadius (i n) (d n)
  let g := fun n => (sliceSlabR_O3 Fs (sl (i n))).flow.base.metric (sl (i n)).time
  let y := fun n => (E.originalMark n).val
  let P := fun n => metricScalarAt (g n) (y n)
  let Q := D.Q
  have source (n : ℕ) : metricScalarAt ((regularSequence Fs sl x hQ).obj (i n)).metric
      (E.originalMark n) = P n / Q (i n) := by
    rw [D.rescale,metricScalarAt_scaleMetric,← div_eq_inv_mul]
    exact congrArg (· / Q (i n)) (actual_terminal_scalar (sliceSlabR_O3 Fs (sl (i n)))
      (E.originalMark n))
  have ratio : Tendsto (fun n => P n / Q (i n)) atTop atTop := by
    apply height_tends_to_infinity E.positive (d := d) (fun n => sub_pos.mpr (E.times n).2.2)
    · simpa only [sub_self] using (tendsto_const_nhds (x := rho)).sub E.reaches
    · exact E.source_product.congr (fun n => congrArg (· * (d n)^2) (source n))
  have age := (hlate.comp (hf.comp E.rows_strict).tendsto_atTop).eventually_ge_atTop
    (ageThreshold 4 1)
  have upper := product.eventually (eventually_lt_nhds
    (show E.scalarLimit < 4 * E.scalarLimit by linarith [E.positive]))
  obtain ⟨ι,hι,inject⟩ := intrinsic_radius_on_neighbors.{u} hκ
  refine ⟨γ,hzero,hray,W,E,κ,hκ,ι,hι,physical,product,capture,volumes,?_⟩
  filter_upwards [ratio.eventually_gt_atTop 3,age,upper,volumes] with n high late size V
  have Qpos := D.positive (i n)
  have Qone : 1 ≤ Q (i n) := hQ (i n)
  have hhigh : 3 * Q (i n) < P n := (lt_div_iff₀ Qpos).mp high
  have ppos : 0 < P n := by linarith
  have pone : 1 ≤ P n := by linarith
  let s := sl (i n)
  let a := Hp.pinchingShift + s.time
  let q := (Hp.parameters.neckRadius s.time ^ 2)⁻¹
  have qpos : 0 < q := by
    dsimp only [q]
    exact inv_pos.mpr (sq_pos_of_pos (Hp.parameters.neckRadius_pos _ s.positive.le))
  have high' : 9*q/4 < P n := by
    have bound : q ≤ Q (i n) := hqQ (i n)
    linarith
  have old : ageThreshold 4 1 ≤ P n * a := by
    have apos : 0 ≤ a := add_nonneg Hp.pinchingShift_pos.le s.positive.le
    have ha : s.time ≤ a := le_add_of_nonneg_left Hp.pinchingShift_pos.le
    exact late.trans (ha.trans (le_mul_of_one_le_left apos pone))
  have grad : gradientAbove (g n) q Hp.C2 := by
    intro v hv w
    obtain ⟨N,_⟩ := sliceSlab_canonical_O3 Hp s v hv
    exact N.gradient w
  have pin : ∀ v, InFixedHamiltonIveyRegion (g n) a v :=
    slice_region_O3 Hp s s.time (slice_precedingR_O3 Fs s).le le_rfl
  obtain ⟨rpos,center,rad,buffer,unit⟩ := endpoint_radius_bounds E.positive Hp.C2_ge_one
    (physical.2.1 n) ppos (show P n * (ℓ n)^2 ≤ 4*E.scalarLimit from size.le)
  exact inject (g n) (complete_closed_metric (g n)) (y n) qpos (zero_lt_one.trans_le Hp.C2_ge_one)
    rpos grad high' old pin buffer unit (volume_tests_mono V center rad)

end RicciFlow.Book.ConeMark

/-!
# Crossing every recent cutoff or finding the cap where a trace starts

The history may contain many surgeries in the test interval. The stage index
at its bottom is chosen from the actual finite record. A single material
spacetime patch represents the original terminal open set in the survivor case.
-/

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace RicciFlow.Book.NeckTrace

universe u
variable (H : ObservedHistory.{u}) (last : Fin (H.eventCount + 1)) {T : ℝ}
  (G : (H.stage last).IncomingSlab (H.time last) T) (L : G.TerminalLimitMetric)

/-- A time fraction shared by every terminal height of one trajectory estimate. -/
def theta (C : ℝ≥0) : ℝ := 1 / (8 * (1 + C))

/-- Choose the bottom stage so that a cutoff exactly at the bottom is
represented by its forward metric. Only strict later events must be crossed. -/
theorem stage_at_bottom {c : ℝ} (hc : 0 ≤ c) :
    ∃ first : Fin (H.eventCount + 1), first ≤ last ∧ H.time first ≤ c ∧
      ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → c < H.time j.succ := by
  by_cases hlast : H.time last ≤ c
  · refine ⟨last, le_rfl, hlast, ?_⟩
    intro j before after
    exact False.elim ((not_lt_of_ge after) (before.trans_lt j.castSucc_lt_succ))
  · have late := lt_of_not_ge hlast
    let t : Icc (0 : ℝ) H.horizon := ⟨c, hc, late.le.trans (H.time_le_horizon_at last)⟩
    refine ⟨H.activeStage t,
      H.time_strictMono.le_iff_le.mp ((H.activeStage_time_le t).trans late.le),
      H.activeStage_time_le t, ?_⟩
    intro j before _
    by_contra! earlier
    exact (not_lt_of_ge (H.le_activeStage t j.succ earlier)) (before.trans_lt j.castSucc_lt_succ)

/-- The time and reciprocal-curvature budgets at terminal scalar scale 3P. -/
theorem window_budget (C : ℝ≥0) {P : ℝ} (hP : 0 < P) :
    0 < theta C ∧ theta C ≤ 1 / 4 ∧ 6 * C * theta C ≤ 1 ∧
      6 * C * (T - (T - theta C / (3 * P))) * (3 * P) ≤ 1 := by
  have den : 0 < 8 * (1 + (C : ℝ)) := by positivity
  have pos : 0 < theta C := one_div_pos.mpr den
  have small : theta C ≤ 1 / 4 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [C.coe_nonneg])
  have used : 6 * C * theta C ≤ 1 := by
    rw [theta, ← mul_div_assoc, mul_one, div_le_iff₀ den, one_mul]
    linarith [C.coe_nonneg]
  refine ⟨pos, small, used, ?_⟩
  have eq : 6 * C * (T - (T - theta C / (3 * P))) * (3 * P) = 6 * C * theta C := by
    field_simp [hP.ne']
    ring
  rwa [eq]

/-- The same open footprint has a Ricci flow on the entire closed test window.
The restriction identities identify its metric with each actual surgical stage. -/
def MaterialPatch (first : Fin (H.eventCount + 1)) (rise : first ≤ last)
    (K : Set G.terminalRegularOpen) (c P : ℝ) (phi : ℝ → ℝ) : Prop :=
  let f := H.backwardSurvivorIncomingFootprintMap first last rise G K
  (∀ x ∈ K, Nonempty (BackwardPointTrace H first last rise x.val)) ∧
  range f = K ∧ Function.Injective f ∧ ∃ (flow : ℝ → SmoothRiemannianMetric ThreeModel
      (H.backwardSurvivorIncomingFootprint first last rise G K)) (hc : c ≤ T),
    (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
      ∀ v ∈ Icc (H.time j.castSucc) (H.time j.succ),
        flow v = ((H.backwardSurvivorSlabMetric first last rise j hf hl v).restrictOpen
          (H.backwardSurvivorIncomingDomain first last rise G)).restrictOpen
            (H.backwardSurvivorIncomingFootprint first last rise G K)) ∧
    (∀ v ∈ Icc (H.time last) T,
      flow v = (H.backwardSurvivorIncomingMetric first last rise G L v).restrictOpen
        (H.backwardSurvivorIncomingFootprint first last rise G K)) ∧
    flow T = localPullMetric L.metric f
      (H.backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first last rise G K) ∧
    IsSolutionOn ({ base := { metric := flow } } : SolutionOn (I := ThreeModel)
      (M := H.backwardSurvivorIncomingFootprint first last rise G K)
      (RealTimeInterval.closed c T hc)) ∧
    ∀ v ∈ Icc c T, ∀ y, normSq0S (flow v) y 4 (metricRm04At (flow v) y) ≤
      (4 * Real.sqrt 3 * (3 * P + phi (12 * P) + phi 0)) ^ 2

/-- A failed trace has its actual terminal point, cutoff event, partial
backward trace and born cap point. The upper bounds refer to that cap. -/
def RecentCap (first : Fin (H.eventCount + 1)) (rise : first ≤ last)
    (K : Set G.terminalRegularOpen) (c P : ℝ) (C : ℝ≥0) (p : CutoffParameters)
    (records : ∀ j : Fin H.eventCount, c < H.time j.succ →
      GeometricCutoffRecord H j p) : Prop :=
  ∃ x ∈ K, ¬ Nonempty (BackwardPointTrace H first last rise x.val) ∧
    ∃ (j : Fin H.eventCount), ∃ hc : c < H.time j.succ, first ≤ j.castSucc ∧
      ∃ hl : j.succ ≤ last, ∃ path : BackwardPointTrace H j.succ last hl x.val,
      ∃ b : (H.event j).RetainedBoundaryIndex, ∃ v : ThreeBall,
        let S := (records j hc).static b
        let born := path.point j.succ le_rfl hl
        (H.event j).transition.trace.presentation
          ((H.event j).transition.trace.capping.cap b.val v) =
          Sum.inl born ∧ born = S.inclusion (S.witness.cap v) ∧
        metricScalarAt (H.event j).outputMetric born < 6 * P ∧ S.neck.scale < 12 * P ∧
        0 < S.neck.scale * (T - H.time j.succ) ∧
        S.neck.scale * (T - H.time j.succ) < 4 * theta C

/-- Fix the bottom and retain which recent records are used on the exceptional branch. -/
def WindowAlternative (K : Set G.terminalRegularOpen) (P : ℝ) (C : ℝ≥0) (phi : ℝ → ℝ)
    (p : CutoffParameters) (records : ∀ j : Fin H.eventCount,
      T - theta C / (3 * P) < H.time j.succ → GeometricCutoffRecord H j p) : Prop :=
  let c := T - theta C / (3 * P)
  ∃ first : Fin (H.eventCount + 1), ∃ rise : first ≤ last, H.time first ≤ c ∧
    (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → c < H.time j.succ) ∧
    (MaterialPatch H last G L first rise K c P phi ∨
      RecentCap H last G first rise K c P C p records)

/-- For a family of sufficiently accurate canonical cap records, the alternative
is geometric. At a first failed crossing the scalar bound follows the trace,
and converts the positive scalar of the newly inserted cap to a bound on its
surgical scale. In the other case all the traces supply one material flow. -/
theorem material_flow_or_cap (D : ℝ) (hD : StandardCap.transitionEnd < D) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (H : ObservedHistory.{u}) (last : Fin (H.eventCount + 1)) {T : ℝ}
        (G : (H.stage last).IncomingSlab (H.time last) T) (L : G.TerminalLimitMetric)
        (K : Set G.terminalRegularOpen), IsOpen K →
      ∀ (q P : ℝ) (C : ℝ≥0) (phi : ℝ → ℝ), 0 < q → q ≤ 3 * P → 0 < P →
      0 ≤ T - theta C / (3 * P) →
      G.flow.base.metric (H.time last) = H.initialMetric last →
      (∀ x ∈ K, metricScalarAt L.metric x ≤ 4 * P) →
      (∀ j : Fin H.eventCount, j.succ ≤ last →
        ∀ y : (H.stage j.castSucc).Carrier, ∀ v ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q < (H.event j).incoming.flow.scalar v y →
          |derivWithin (fun t => (H.event j).incoming.flow.scalar t y) (Iic v) v| ≤
            C * (H.event j).incoming.flow.scalar v y ^ 2) →
      (∀ y ∈ K, ∀ v ∈ Ioo (H.time last) T, q < G.flow.scalar v y.val →
        |derivWithin (fun t => G.flow.scalar t y.val) (Iic v) v| ≤
          C * G.flow.scalar v y.val ^ 2) →
      AdmissiblePinchingFunction phi →
      (∀ j : Fin H.eventCount, j.succ ≤ last → PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ)) phi) →
      PhiAlmostNonnegative G.flow (Ico (H.time last) T) phi →
      ∀ (p : CutoffParameters) (records : ∀ j : Fin H.eventCount,
        T - theta C / (3 * P) < H.time j.succ → GeometricCutoffRecord H j p),
      D ≤ p.modelRadius → p.modelAccuracy ≤ ε → 2 ≤ p.modelOrder →
      (∀ j hj b, ((records j hj).static b).hasCanonicalWindow) →
      WindowAlternative H last G L K P C phi p records := by
  obtain ⟨ε,hε,capPositive⟩ :=
    exists_presented_cap_scalar_lower_bound_of_canonical_window_core.{u} D hD
  refine ⟨ε,hε,?_⟩
  intro H last T G L K hK q P C phi hq hqP hP room initial scalar deriv final adm pin endpin
    p records large accurate order canonical
  let c := T - theta C / (3 * P)
  obtain ⟨first,rise,early,cross⟩ := stage_at_bottom H last room
  obtain ⟨θpos,θquarter,budget,timeBudget⟩ := window_budget (T := T) C hP
  have hcs : c ≤ T := sub_le_self _ (div_nonneg θpos.le (by positivity))
  obtain outcome := H.backward_traces_on_set_or_recent_presented_cap first last rise G L initial K
    hq hqP θquarter budget cross (fun x hx => (scalar x hx).trans (by linarith))
    (fun j _ hl => deriv j hl) final
    (fun j hf hl => (records j (cross j hf hl)).old_eq_retained)
    (fun j hf hl => (records j (cross j hf hl)).static)
    (fun j hf hl b v => capPositive _ large accurate order _ (canonical j (cross j hf hl) b) v)
  refine ⟨first,rise,early,cross,?_⟩
  rcases outcome with allTraces | ⟨x,hx,j,hf,hl,path,b,v,failed,pres,born,low,scale,age,young,_⟩
  · left
    obtain ⟨cover,flow,slabs,terminal,metric,sol,bounds⟩ :=
      H.exists_backwardSurvivorIncomingFootprint_curvature_bound first last rise G L initial K
        hq hqP adm (fun j _ hl => deriv j hl) final (fun j _ hl => pin j hl) endpin
        (fun x hx => (scalar x hx).trans (by linarith)) allTraces early hcs timeBudget
    exact ⟨allTraces, cover.trans hK.interior_eq,
      H.backwardSurvivorIncomingFootprintMap_injective first last rise G K, flow, hcs, slabs,
      terminal, metric, sol, by
      simpa only [show 4 * (3 * P) = 12 * P by ring] using bounds⟩
  · right
    exact ⟨x,hx,failed,j,cross j hf hl,hf,hl,path,b,v,pres,born,by linarith,
      by linarith,age,young⟩

/-- A lower bound on all the recorded cutoff heights rules out a cap with
height strictly below 12P. Thus a full smooth material flow exists. -/
theorem material_of_cutoff_scales {K : Set G.terminalRegularOpen} {P : ℝ} {C : ℝ≥0}
    {phi : ℝ → ℝ} {p : CutoffParameters}
    {records : ∀ j : Fin H.eventCount, T - theta C / (3 * P) < H.time j.succ →
      GeometricCutoffRecord H j p}
    (outcome : WindowAlternative H last G L K P C phi p records)
    (fine : ∀ j hj b, 12 * P ≤ ((records j hj).static b).neck.scale) :
    ∃ first : Fin (H.eventCount + 1), ∃ rise : first ≤ last,
      H.time first ≤ T - theta C / (3 * P) ∧
      MaterialPatch H last G L first rise K (T - theta C / (3 * P)) P phi := by
  obtain ⟨first,rise,early,_,branch⟩ := outcome
  refine ⟨first,rise,early,?_⟩
  rcases branch with patch | cap
  · exact patch
  · obtain ⟨x,hx,failed,j,hj,hfirst,hl,path,b,v,_,_,_,scale,_⟩ := cap
    exact False.elim ((not_lt_of_ge (fine j hj b)) scale)

end RicciFlow.Book.NeckTrace

/-!
# The backward time and the curvature bound in moving-mark units

A fixed time fraction in scalar units stays positive in the distance units
of the second blow-up. Sublinearity of the Hamilton–Ivey function makes the
actual material curvature bound uniform in these same units.
-/

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Topology NNReal

namespace RicciFlow.Book.NeckTrace

/-- Both dimensionless quantities have a limit on the same rows. On a
material patch, its curvature upper bound is the second expression times
4√3. Its backward duration divided by ℓ² is the first expression. -/
theorem window_limits {P ℓ : ℕ → ℝ} {A : ℝ} (hA : 0 < A)
    (hP : Tendsto P atTop atTop)
    (scale : Tendsto (fun n => P n * (ℓ n) ^ 2) atTop (𝓝 A))
    (C : ℝ≥0) {phi : ℝ → ℝ} (adm : AdmissiblePinchingFunction phi) :
    Tendsto (fun n => (theta C / (3 * P n)) / (ℓ n) ^ 2) atTop (𝓝 (theta C / (3 * A))) ∧
    Tendsto (fun n => (3 * P n + phi (12 * P n) + phi 0) * (ℓ n) ^ 2)
      atTop (𝓝 (3 * A)) := by
  have h12 : Tendsto (fun n => 12 * P n) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) hP
  have relative : Tendsto (fun n => phi (12 * P n) / P n) atTop (𝓝 0) := by
    have small := (adm.quotientTendsto.comp h12).mul_const 12
    have result : Tendsto (fun n => (phi (12 * P n) / (12 * P n)) * 12) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, zero_mul] using small
    apply result.congr'
    filter_upwards [hP.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
  have bound : Tendsto (fun n => 3 + phi (12 * P n) / P n + phi 0 / P n) atTop (𝓝 3) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds (x := (3:ℝ))).add relative).add
        ((tendsto_const_nhds (x := phi 0)).div_atTop hP)
  constructor
  · have corr := (tendsto_const_nhds (x := theta C)).div
      (scale.const_mul 3) (mul_ne_zero (by norm_num) hA.ne')
    apply corr.congr (fun n => ?_)
    change theta C / (3 * (P n * (ℓ n) ^ 2)) = theta C / (3 * P n) / (ℓ n) ^ 2
    rw [div_div, mul_assoc]
  · apply (bound.mul scale).congr'
    filter_upwards [hP.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']

/-- If every surgical radius is at most h and h/ℓ tends to zero, eventually
every surgical curvature height is at least 12P. The estimate is uniform
over any number of recent surgeries or cap charts. -/
theorem eventually_fine_cutoff_heights {P ℓ h : ℕ → ℝ} {A : ℝ}
    (length : ∀ n, 0 < ℓ n)
    (scale : Tendsto (fun n => P n * (ℓ n) ^ 2) atTop (𝓝 A))
    (fine : Tendsto (fun n => h n / ℓ n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ S : ℝ, 0 < S → 1 / Real.sqrt S ≤ h n → 12 * P n ≤ S := by
  have vanishes : Tendsto (fun n => 12 * P n * (h n) ^ 2) atTop (𝓝 0) := by
    have limit := (scale.mul (fine.pow 2)).const_mul 12
    rw [zero_pow (by decide : 2 ≠ 0), mul_zero, mul_zero] at limit
    apply limit.congr (fun n => ?_)
    field_simp [(length n).ne']
  filter_upwards [vanishes.eventually (eventually_lt_nhds zero_lt_one)] with n hn
  intro S hS hr
  have hs : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS
  have hh : 0 < h n := (one_div_pos.mpr hs).trans_le hr
  have hsquare : 1 ≤ (h n) ^ 2 * S := by
    have h1 := (div_le_iff₀ hs).mp hr
    have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h1 2
    simpa only [one_pow, mul_pow, Real.sq_sqrt hS.le] using h2
  have bound : (12 * P n) * (h n) ^ 2 ≤ S * (h n) ^ 2 := by
    linarith [mul_comm S ((h n) ^ 2)]
  exact le_of_mul_le_mul_right bound (sq_pos_of_pos hh)

end RicciFlow.Book.NeckTrace

noncomputable section

open Filter Set DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open GC.LongTime GC.LongTime.Ch12 RicciFlow.Book.CanonicalRadius RicciFlow.Book.NeckTrace
open scoped Topology Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Book.SurgeryNeckTrace

universe u

/-- On the actual regular observation, K consists of all points over the
entire terminal ball of radius 1/(C sqrt P) in the original stage metric. -/
def ObservedWindow {P₀ : OrientedThreeStage.{u}} {g₀ : P₀.Metric}
    (Fs : GC.Interface.RawSurgery P₀ g₀) (s : RegularSlice Fs.observation)
    (z : (s.stage).Carrier) (C : ℝ) (Ctime : ℝ≥0) (phi : ℝ → ℝ) : Prop :=
  let H := (sliceHistoryR_O3 Fs s).toHistory
  let last := Fin.last H.eventCount
  let S := sliceSlabR_O3 Fs s
  let G := S.restrictIncoming le_rfl S.lt le_rfl
  let g := S.flow.base.metric s.time
  let P := metricScalarAt g z
  let K : Set G.terminalRegularOpen :=
    Subtype.val ⁻¹' riemannianBallOf g z (1 / (C * Real.sqrt P))
  ∃ p : CutoffParameters, ∃ records : ∀ j : Fin H.eventCount,
      s.time - theta Ctime / (3 * P) < H.time j.succ → GeometricCutoffRecord H j p,
    WindowAlternative H last G (S.endpointTerminalLimitMetric (H.stage last)) K P Ctime phi p records

/-- For one surgery profile with the standard late canonical cap records and
time-derivative estimates, the alternative holds at every sufficiently late
high regular mark. Neither traces nor a cap scalar lower bound are inputs. -/
theorem regular_observation_window {P₀ : OrientedThreeStage.{u}} {g₀ : P₀.Metric}
    {Fs : GC.Interface.RawSurgery P₀ g₀} {δ : ℝ → ℝ}
    (Hp : GC.LongTime.AnalyticSurgeryProfile Fs δ) (Ctime : ℝ≥0) (hP2 : P2_O2 Hp Ctime)
    (hP5 : P5_O3 Hp) :
    ∃ phi : ℝ → ℝ, AdmissiblePinchingFunction phi ∧ ∃ T₀ : ℝ,
      ∀ (s : RegularSlice Fs.observation), T₀ ≤ s.time → ∀ z : s.stage.Carrier,
      let g := (sliceSlabR_O3 Fs s).flow.base.metric s.time
      let P := metricScalarAt g z
      1 ≤ P → 9 * (Hp.parameters.neckRadius s.time ^ 2)⁻¹ / 4 < P →
        ObservedWindow Fs s z Hp.C2 Ctime phi := by
  obtain ⟨phi,adm,pin⟩ := slice_pinching_O3 Hp
  let D := StandardCap.transitionEnd + 1
  obtain ⟨ε,heps,outcome⟩ := material_flow_or_cap.{u} D (lt_add_one _)
  obtain ⟨Trec,lateRecords⟩ := hP5 D ε 2 heps
  refine ⟨phi,adm,max 0 Trec + 1,?_⟩
  intro s hT z g P pone high
  let H := (sliceHistoryR_O3 Fs s).toHistory
  let last := Fin.last H.eventCount
  let S := sliceSlabR_O3 Fs s
  let G := S.restrictIncoming le_rfl S.lt le_rfl
  let L := S.endpointTerminalLimitMetric (H.stage last)
  let q := (Hp.parameters.neckRadius s.time ^ 2)⁻¹
  let c := s.time - theta Ctime / (3 * P)
  let K : Set G.terminalRegularOpen :=
    Subtype.val ⁻¹' riemannianBallOf g z (1 / (Hp.C2 * Real.sqrt P))
  have hopen : IsOpen K :=
    (isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g z) continuous_const).preimage
      continuous_subtype_val
  have pos : 0 < P := zero_lt_one.trans_le pone
  have cpos := zero_lt_one.trans_le Hp.C2_ge_one
  have qpos : 0 < q := inv_pos.mpr (sq_pos_of_pos (Hp.parameters.neckRadius_pos _ s.positive.le))
  have grad : gradientAbove g q Hp.C2 := fun y hy v => (sliceSlab_canonical_O3 Hp s y hy).choose.gradient v
  have scalar (x : G.terminalRegularOpen) (hx : x ∈ K) : metricScalarAt L.metric x ≤ 4 * P := by
    have inside : x.val ∈ riemannianClosedBallOf g z (1 / (Hp.C2 * Real.sqrt P)) :=
      (show riemannianEDistOf g z x.val < _ from hx).le
    exact (RicciFlow.Book.ConeMark.actual_terminal_scalar S x).le.trans
      (high_curvature_core g qpos cpos grad high inside).2
  obtain ⟨_,quarter,_,_⟩ := window_budget (T := s.time) Ctime pos
  have length : theta Ctime / (3 * P) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have floor : Trec ≤ c := by dsimp only [c]; linarith [le_max_right 0 Trec]
  have room : 0 ≤ c := by dsimp only [c]; linarith [le_max_left 0 Trec]
  obtain ⟨p,_,_,_,large,accurate,order,recs,canonical⟩ := lateRecords (sliceIndexR_O3 Fs s)
  let H₀ := Fs.tower.history (sliceIndexR_O3 Fs s)
  let k₀ := sliceStageR_O3 Fs s
  let records : ∀ j : Fin H.eventCount, c < H.time j.succ → GeometricCutoffRecord H j p :=
    fun j hj => H₀.geometricCutoffRecordOfPrefix k₀
      (recs (Fin.castLE (Nat.le_of_lt_succ k₀.isLt) j) (floor.trans hj.le))
  have detail : ∀ j hj b, ((records j hj).static b).hasCanonicalWindow :=
    fun j hj b => canonical _ _ b
  refine ⟨p,records,?_⟩
  apply outcome H last G L K hopen q P Ctime phi qpos (by dsimp only [q] at *; linarith) pos
    room (sliceSlabR_initial_O3 Fs s) scalar _ _ adm _ (pin s).2.2 p records large accurate order detail
  · intro j _ y v hv above
    exact sliceHistory_eventSlabsDerivative_O3 Hp s Ctime q hP2 le_rfl j (Fin.castSucc_lt_last j)
      y v hv above
  · intro y _ v hv above
    exact sliceSlab_derivative_O3 Hp s Ctime q hP2 le_rfl y.val v hv above
  · exact fun j _ => (pin s).1 j

end RicciFlow.Book.SurgeryNeckTrace

namespace RicciFlow.Book.ConeMark

universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

private local instance {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) :
    SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel G.terminalRegularOpen.isOpen)




/-- The terminal injectivity estimate and the backward surgery alternative
hold on exactly the same selected rows and physical marks. The clock and the
curvature coefficient have limits in the same endpoint units. -/
theorem backward_windows_from_regular_surgery_slices {P₀ : OrientedThreeStage.{u}} {g₀ : P₀.Metric}
    {Fs : GC.Interface.RawSurgery P₀ g₀} {δ : ℝ → ℝ}
    (Hp : GC.LongTime.AnalyticSurgeryProfile Fs δ) (Ctime : ℝ≥0) (hP2 : P2_O2 Hp Ctime)
    (hP5 : P5_O3 Hp)
    (sl : ℕ → RegularSlice Fs.observation)
    (x : ∀ i, ((sliceSlabR_O3 Fs (sl i)).restrictIncoming le_rfl (sliceSlabR_O3 Fs (sl i)).lt le_rfl).terminalRegularOpen)
    (hQ : ∀ i, 1 ≤ (sliceSlabR_O3 Fs (sl i)).flow.scalar (sl i).time (x i).val)
    (hqQ : ∀ i, (Hp.parameters.neckRadius (sl i).time ^ 2)⁻¹ ≤ (sliceSlabR_O3 Fs (sl i)).flow.scalar (sl i).time (x i).val)
    (hqlim : Tendsto (fun i => (Hp.parameters.neckRadius (sl i).time ^ 2)⁻¹ / (sliceSlabR_O3 Fs (sl i)).flow.scalar (sl i).time (x i).val) atTop (𝓝 0))
    {alpha : ℝ} (halpha : 0 < alpha) (halpha1 : alpha < 1 / 2000000)
    (heps : 13000 * (13000 * Hp.epsilon) ≤
      min (neckModelTolerance (alpha / 26000)) ((alpha / 26000) / 64))
    {rho : ℝ} (hrho : 0 < rho) (f : ℕ → ℕ) (hf : StrictMono f)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrlim : Tendsto r atTop (𝓝 rho))
    (Pl : PointedRiemannianManifold.{u, 0, 0} ThreeModel)
    (F : PointedRiemannianConvergenceMaps
      (regularSequence Fs sl x hQ) Pl f)
    (M : MetricConvergenceData F)
    (hcanonical : ∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    (hradial : ∀ z : Pl.M, riemannianEDistOf Pl.metric Pl.basepoint z < ENNReal.ofReal rho)
    (hcompact : ∀ R : ℝ, 0 ≤ R → R < rho →
      IsCompact (riemannianClosedBallOf Pl.metric Pl.basepoint R))
    (hcapture : ∀ n, riemannianClosedBallOf
      (scaleMetric ((sliceSlabR_O3 Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((sliceSlabR_O3 Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistoryR_O3 Fs (sl (f n))).stage (Fin.last (sliceHistoryR_O3 Fs (sl (f n))).eventCount))).metric)
      (x (f n)) (r n) ⊆ F.target n)
    (hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y ∈ F.source n, ∀ v : TangentSpace ThreeModel y,
      (1 - ε) * Pl.metric.inner y v v ≤
        (scaleMetric ((sliceSlabR_O3 Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val)
          (zero_lt_one.trans_le (hQ (f n)))
          ((sliceSlabR_O3 Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistoryR_O3 Fs (sl (f n))).stage (Fin.last (sliceHistoryR_O3 Fs (sl (f n))).eventCount))).metric).inner (F.map n y)
          (mfderiv ThreeModel ThreeModel (F.map n) y v)
          (mfderiv ThreeModel ThreeModel (F.map n) y v))
    (z : ∀ n, ((sliceSlabR_O3 Fs (sl (f n))).restrictIncoming le_rfl (sliceSlabR_O3 Fs (sl (f n))).lt le_rfl).terminalRegularOpen)
    (hfinite : ∀ n, riemannianEDistOf
      (scaleMetric ((sliceSlabR_O3 Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((sliceSlabR_O3 Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistoryR_O3 Fs (sl (f n))).stage (Fin.last (sliceHistoryR_O3 Fs (sl (f n))).eventCount))).metric)
      (x (f n)) (z n) ≠ ⊤)
    (hdist : Tendsto (fun n => (riemannianEDistOf
      (scaleMetric ((sliceSlabR_O3 Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((sliceSlabR_O3 Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistoryR_O3 Fs (sl (f n))).stage (Fin.last (sliceHistoryR_O3 Fs (sl (f n))).eventCount))).metric)
      (x (f n)) (z n)).toReal) atTop (𝓝 rho))
    (hhigh : Tendsto (fun n => metricScalarAt
      ((sliceSlabR_O3 Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistoryR_O3 Fs (sl (f n))).stage (Fin.last (sliceHistoryR_O3 Fs (sl (f n))).eventCount))).metric (z n) /
        (sliceSlabR_O3 Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val) atTop atTop)
    (hQlim : Tendsto (fun n => (sliceSlabR_O3 Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val) atTop atTop)
    (hlate : Tendsto (fun i => (sl i).time) atTop atTop) :
    ∃ γ : ℝ → Pl.M, γ 0 = Pl.basepoint ∧ UnitRay Pl.metric γ rho ∧
      ∃ W : TopologicalSpace.Opens Pl.M,
      ∃ E : MarkedEnd (regularSequence Fs sl x hQ) f Pl F W γ rho ((1-alpha)/alpha^2),
        ∃ phi : ℝ → ℝ, AdmissiblePinchingFunction phi ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ ι : ℝ, 0 < ι ∧ PhysicalConclusion (regularPhysical Fs sl x hQ) (fun i => (sl i).time) E ∧
        let i := f ∘ E.rows
        let d := fun n => rho - E.times n
        let ℓ := fun n => (regularPhysical Fs sl x hQ).secondRadius (i n) (d n)
        Tendsto (fun n => (sliceSlabR_O3 Fs (sl (i n))).flow.scalar (sl (i n)).time
          (E.originalMark n).val * (ℓ n)^2) atTop (𝓝 E.scalarLimit) ∧
        (∀ᶠ n in atTop, riemannianClosedBallOf
          ((sliceSlabR_O3 Fs (sl (i n))).flow.base.metric (sl (i n)).time)
          (E.originalMark n).val (ℓ n/128) ⊆
          (fun y : W => (markMap (regularSequence Fs sl x hQ) f Pl F W (E.rows n) y).val) ''
            (riemannianClosedBallOf (Pl.metric.restrictOpen W) (E.marks n) (d n/8) ∩
              {y : W | (y : Pl.M) ∈ F.source (E.rows n)})) ∧
        (∀ᶠ n in atTop, VolumeTests ((sliceSlabR_O3 Fs (sl (i n))).flow.base.metric (sl (i n)).time)
          (E.originalMark n).val (ℓ n/(8*Real.sqrt E.scalarLimit))
          (ℓ n/(4*Real.sqrt E.scalarLimit)) κ) ∧
        (∀ᶠ n in atTop, let g := (sliceSlabR_O3 Fs (sl (i n))).flow.base.metric (sl (i n)).time
          let r := ℓ n / (64 * Hp.C2 * Real.sqrt E.scalarLimit)
          ∀ w ∈ riemannianBallOf g (E.originalMark n).val r,
            ENNReal.ofReal (ι * r) ≤ intrinsicInjectivityRadiusOf g (complete_closed_metric g) w) ∧
        let P := fun n => (sliceSlabR_O3 Fs (sl (i n))).flow.scalar (sl (i n)).time
          (E.originalMark n).val
        Tendsto (fun n => (NeckTrace.theta Ctime / (3 * P n)) / (ℓ n)^2) atTop
          (𝓝 (NeckTrace.theta Ctime / (3 * E.scalarLimit))) ∧
        Tendsto (fun n => (3 * P n + phi (12 * P n) + phi 0) * (ℓ n)^2)
          atTop (𝓝 (3 * E.scalarLimit)) ∧
        ∀ᶠ n in atTop, SurgeryNeckTrace.ObservedWindow Fs (sl (i n)) (E.originalMark n).val
          Hp.C2 Ctime phi := by
  obtain ⟨γ,hzero,hray,W,E,κ,hκ,ι,hι,physical,product,capture,vol,inj⟩ :=
    intrinsic_radius_from_regular_surgery_slices Hp Ctime hP2 sl x hQ hqQ hqlim halpha halpha1
      heps hrho f hf r hr hrlim Pl F M hcanonical hradial hcompact hcapture hlower z hfinite
      hdist hhigh hQlim hlate
  obtain ⟨phi,adm,T₀,window⟩ := SurgeryNeckTrace.regular_observation_window Hp Ctime hP2 hP5
  let D := regularPhysical Fs sl x hQ
  let i := f ∘ E.rows
  let d := fun n => rho - E.times n
  let ℓ := fun n => D.secondRadius (i n) (d n)
  let g := fun n => (sliceSlabR_O3 Fs (sl (i n))).flow.base.metric (sl (i n)).time
  let y := fun n => (E.originalMark n).val
  let P := fun n => metricScalarAt (g n) (y n)
  let Q := D.Q
  have source (n : ℕ) : metricScalarAt ((regularSequence Fs sl x hQ).obj (i n)).metric
      (E.originalMark n) = P n / Q (i n) := by
    rw [D.rescale,metricScalarAt_scaleMetric,← div_eq_inv_mul]
    exact congrArg (· / Q (i n)) (actual_terminal_scalar (sliceSlabR_O3 Fs (sl (i n)))
      (E.originalMark n))
  have ratio : Tendsto (fun n => P n / Q (i n)) atTop atTop := by
    apply height_tends_to_infinity E.positive (d := d) (fun n => sub_pos.mpr (E.times n).2.2)
    · simpa only [sub_self] using (tendsto_const_nhds (x := rho)).sub E.reaches
    · exact E.source_product.congr (fun n => congrArg (· * (d n)^2) (source n))
  have pgrow : Tendsto P atTop atTop := by
    apply tendsto_atTop_mono' _ _ ratio
    filter_upwards [ratio.eventually_gt_atTop 0] with n hn
    have hp : 0 < P n := (div_pos_iff_of_pos_right (D.positive _)).mp hn
    exact div_le_self hp.le (hQ _)
  obtain ⟨clock,tensor⟩ := NeckTrace.window_limits E.positive pgrow product Ctime adm
  refine ⟨γ,hzero,hray,W,E,phi,adm,κ,hκ,ι,hι,physical,product,capture,vol,inj,clock,tensor,?_⟩
  have late := (hlate.comp (hf.comp E.rows_strict).tendsto_atTop).eventually_ge_atTop T₀
  filter_upwards [late,pgrow.eventually_ge_atTop 1,ratio.eventually_gt_atTop 3] with n hn hp nh
  apply window _ hn _ hp
  have high : 3 * Q (i n) < P n := (lt_div_iff₀ (D.positive _)).mp nh
  have bound : (Hp.parameters.neckRadius (sl (i n)).time ^ 2)⁻¹ ≤ Q (i n) := hqQ _
  have qpos := D.positive (i n)
  change 9 * (Hp.parameters.neckRadius (sl (i n)).time ^ 2)⁻¹ / 4 < P n
  linarith

end RicciFlow.Book.ConeMark

/-!
# A cap birth has a curvature scale comparable to the terminal height

The upper cap-model bound and the reciprocal scalar estimate on an actual
partial trace give the direction missing from the backward alternative.
-/

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Surgery DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff NNReal

namespace RicciFlow.Book.NeckTrace

universe u

/-- Quantify the lower scalar at the beginning of a short trace. -/
theorem birth_scalar_lower {P q terminal birth err : ℝ} (hP : 0 < P) (hq : 0 < q)
    (threshold : q ≤ P / 3) (height : 4 * P / 9 ≤ terminal)
    (recip : |(max q birth)⁻¹ - (max q terminal)⁻¹| ≤ err)
    (time : err ≤ 1 / (18 * P)) : 2 * P / 5 < birth := by
  have base : 0 < 4 * P / 9 := by positivity
  have hi := inv_anti₀ base (height.trans (le_max_right q terminal))
  have inv : (max q birth)⁻¹ < (2 * P / 5)⁻¹ := by
    calc (max q birth)⁻¹ ≤ (4 * P / 9)⁻¹ + 1 / (18 * P) := by linarith [(abs_le.mp recip).2]
      _ < (2 * P / 5)⁻¹ := by field_simp; linarith
  have bpos : 0 < 2 * P / 5 := by positivity
  have grows := (inv_lt_inv₀ (hq.trans_le (le_max_left q birth)) bpos).mp inv
  rcases lt_max_iff.mp grows with lo | yes
  · linarith
  · exact yes

/-- A single dimensional cap constant works for all births in sufficiently
accurate canonical charts. The time estimate is measured from this very
birth to the marked terminal slice, across every event met by the trace. -/
theorem comparable_cap_at_birth :
    ∃ B : ℝ, 0 < B ∧ ∀ (H : ObservedHistory.{u}) (j : Fin H.eventCount)
      (last : Fin (H.eventCount + 1)) (hl : j.succ ≤ last) {T : ℝ}
      (G : (H.stage last).IncomingSlab (H.time last) T) (L : G.TerminalLimitMetric),
    G.flow.base.metric (H.time last) = H.initialMetric last →
    ∀ (x : G.terminalRegularOpen) (path : BackwardPointTrace H j.succ last hl x.val)
      (q P θ : ℝ) (C : ℝ≥0), 0 < q → q ≤ P / 3 → 0 < P →
    4 * P / 9 ≤ metricScalarAt L.metric x →
    6 * C * θ ≤ 1 → T - θ / (3 * P) ≤ H.time j.succ →
    (∀ k : Fin H.eventCount, j.succ ≤ k.castSucc → k.succ ≤ last →
      ∀ y : (H.stage k.castSucc).Carrier, ∀ v ∈ Ioo (H.time k.castSucc) (H.time k.succ),
        q < (H.event k).incoming.flow.scalar v y →
          |derivWithin (fun t => (H.event k).incoming.flow.scalar t y) (Iic v) v| ≤
            C * (H.event k).incoming.flow.scalar v y ^ 2) →
    (∀ v ∈ Ioo (H.time last) T, q < G.flow.scalar v x.val →
      |derivWithin (fun t => G.flow.scalar t x.val) (Iic v) v| ≤ C * G.flow.scalar v x.val ^ 2) →
    ∀ {fixed : StaticCapScaffold} {D accuracy : ℝ} {m : ℕ} {b : (H.event j).RetainedBoundaryIndex}
      (chart : (H.event j).PresentedStaticCap fixed D m accuracy b), chart.hasCanonicalWindow →
      StandardCap.transitionEnd < D → accuracy ≤ 1 / 2 → 2 ≤ m → ∀ v : ThreeBall,
      path.point j.succ le_rfl hl = chart.inclusion (chart.witness.cap v) →
      let birth := metricScalarAt (H.event j).outputMetric (path.point j.succ le_rfl hl)
      2 * P / 5 < birth ∧ birth ≤ B * chart.neck.scale := by
  obtain ⟨B,hB,model⟩ := exists_uniform_presented_cap_scalar_abs_bound_of_canonical_window.{u}
  refine ⟨B,hB,?_⟩
  intro H j last hl T G L initial x path q P θ C hq small hP height budget time
    bound final fixed D accuracy m b chart canonical large precise order v born birth
  have recip := path.inv_max_scalar_initial_sub_incoming_terminal_le G L initial x hq
    (fun k hf hk t ht high => bound k hf hk _ t ht high) final
  rw [← H.event_output j] at recip
  have spent : (C : ℝ) * (T - H.time j.succ) ≤ 1 / (18 * P) := by
    have low := mul_le_mul_of_nonneg_left (show T - H.time j.succ ≤ θ / (3 * P) by linarith) C.2
    calc (C : ℝ) * (T - H.time j.succ) ≤ C * (θ / (3 * P)) := low
      _ ≤ 1 / (18 * P) := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right budget hP.le]
  refine ⟨birth_scalar_lower hP hq small height recip spent,?_⟩
  have cap := model (H.event j) large precise order chart canonical v
  dsimp only [birth]
  rw [born, ← chart.scalar_eq (H.event j)]
  exact (le_abs_self _).trans cap

end RicciFlow.Book.NeckTrace

/-!
# Terminal curvature derivatives from a refined chart of a cap birth

The ambient cutoff records describe all events, including early ones.
Only the birth chart needs the late accuracy and order used to start
the standard-cap estimates.
-/

set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Surgery DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
open scoped Manifold ContDiff NNReal ENNReal
namespace RicciFlow.Book.NeckTrace
universe u
private local instance : Fact (Module.finrank ℝ ThreeSpace = 3) := ⟨by simp⟩

/-- Estimate a terminal closed ball reached from an inserted point. The chart
may be a high-order refinement of the data in the ambient cutoff record.
Its scale and the scalar threshold are compared in the hypotheses. -/
theorem terminal_jets_of_independent_birth_chart
    (N : ℕ) (D r eps : ℝ) (C : ℝ≥0)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : StandardCap.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) :
    ∃ C₀ η ε₀ δ₀ B : ℝ, 0 < C₀ ∧ 1 ≤ B ∧ 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ (H : ObservedHistory.{u}) (j : Fin H.eventCount) (last : Fin (H.eventCount + 1))
        (hle : j.succ ≤ last) (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s)
        (L : G.TerminalLimitMetric), G.flow.base.metric (H.time last) = H.initialMetric last →
      ∀ (ambient : CutoffParameters)
        (records : ∀ k : Fin H.eventCount, GeometricCutoffRecord H k ambient)
        (parameters : CutoffParameters) (b : (H.event j).RetainedBoundaryIndex)
        (S : (H.event j).PresentedStaticCap parameters.fixed parameters.modelRadius
          parameters.modelOrder parameters.modelAccuracy b),
      S.hasCanonicalWindow → D + 1 ≤ parameters.modelRadius →
      max ⌈eps⁻¹⌉₊ N + 2 ≤ parameters.modelOrder → parameters.modelAccuracy ≤ ε₀ →
      ∀ q₀ a₀ : ℝ, 0 < q₀ → q₀ ≤ C₀ * S.neck.scale →
      1 ≤ a₀ * S.neck.scale →
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ k : Fin H.eventCount, j.succ ≤ k.castSucc → k.succ ≤ last → ∀ c,
        (records k).delta c ≤ δ₀) →
      (∀ k : Fin H.eventCount, j.succ ≤ k.castSucc → k.succ ≤ last →
        ∀ y : (H.stage k.castSucc).Carrier, ∀ t ∈ Ioo (H.time k.castSucc) (H.time k.succ),
          q₀ < (H.event k).incoming.flow.scalar t y →
          |derivWithin (fun v => (H.event k).incoming.flow.scalar v y) (Iic t) t| ≤
            C * (H.event k).incoming.flow.scalar t y ^ 2) →
      (∀ y : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s, q₀ < G.flow.scalar t y →
        |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2) →
      S.neck.scale * (s - H.time j.succ) ≤ η →
      ∀ (z : ThreeBall) (x : G.terminalRegularOpen)
        (A : BackwardPointTrace H j.succ last hle x.val),
      A.point j.succ le_rfl hle = S.inclusion (S.witness.cap z) →
      ∀ (Q Cscale d ρ : ℝ) (hQ : 0 < Q), 0 < Cscale →
      S.neck.scale ≤ Cscale * Q → 0 ≤ d → 0 ≤ ρ →
      ∀ y : G.terminalRegularOpen,
      riemannianEDistOf L.metric x y ≤ ENNReal.ofReal (d / Real.sqrt Q) →
      2 * StandardCap.transitionEnd + (d + ρ) * Real.sqrt Cscale < r / 2 →
      ∀ p ∈ riemannianClosedBallOf L.metric y (ρ / Real.sqrt Q), ∀ k ≤ N,
        curvDerivNormSq k (scaleMetric Q hQ L.metric) p ≤ Cscale ^ (k+2) * B ∧
        curvDerivNorm k (scaleMetric Q hQ L.metric) p ≤ Real.sqrt (Cscale ^ (k+2) * B) := by
  obtain ⟨C₀, hC₀, _, η, ε₀, δ₀, B, hB, hη, hε₀, hεhalf, hδ₀, hprepared⟩ :=
    exists_uniform_prepared_incoming_cap_closedBall_curvature_derivative_bound.{u, 0, 0, u}
      N D r eps C heps hepssmall hr hfit
  refine ⟨C₀, η, ε₀, δ₀, B, hC₀, hB, hη, hε₀, hεhalf, hδ₀, ?_⟩
  intro H j last hle s G L hinit ambient records parameters b S hcanonical hmargin hm hε q₀ a₀ hq₀
    hq₀cap hacap hfixed hlower hδ hderiv hfinal htime z x A hbirth Q Cscale d ρ hQ hCscale
    hscale hd hρ y hnear hreserve
  obtain ⟨x₀, δ, k, datum, w, hdatum, hmetric, hcap⟩ := hcanonical
  obtain ⟨u, hu, hucap⟩ := hcap z
  have hD : 0 < D := by
    have := StandardCap.transitionEnd_pos
    have := inv_pos.mpr heps
    linarith
  let inc : standardCapWindow D → standardCapWindow parameters.modelRadius :=
    TopologicalSpace.Opens.inclusion (by
      intro v hv
      change ‖v‖ < parameters.modelRadius + 1
      change ‖v‖ < D + 1 at hv
      linarith)
  let uSmall : standardCapWindow D := ⟨u.val, by
    change ‖u.val‖ < D + 1
    have := inv_pos.mpr heps
    linarith⟩
  have hinc : inc uSmall = u := Subtype.ext rfl
  have hmetric' : ∀ v (a b : TangentSpace ThreeModel v), w.windowMetric.inner v a b =
      S.neck.scale * (H.initialMetric j.succ).inner (S.window v)
        (mfderiv ThreeModel ThreeModel S.window v a)
        (mfderiv ThreeModel ThreeModel S.window v b) := by
    intro v a b
    rw [← H.event_output j]
    exact hmetric v a b
  have hbirth' : A.point j.succ le_rfl hle = (S.window ∘ inc) uSmall := by
    rw [Function.comp_apply, hinc, hucap]
    exact hbirth
  obtain ⟨Ξ, hΞ, hΞbirth, hΞpoint, hΞmetric, hΞjets, hball⟩ :=
    hprepared w hmargin hm hε H j.succ last hle s G L hinit S.window S.window_smooth
      S.neck.scale q₀ a₀ S.neck.scale_pos hq₀ hq₀cap hacap hmetric' ambient records
      hfixed hlower hδ hderiv hfinal htime uSmall x A hbirth'
  apply hball Q Cscale d ρ hQ hCscale hscale hd hρ y hnear
  change 2 * ‖u.val‖ + (d + ρ) * Real.sqrt Cscale < r / 2
  linarith


end RicciFlow.Book.NeckTrace

/-!
# Uniform terminal curvature derivatives on either backward history

Regularity comes from tracing a larger ball or from a high-order chart of the
particular cap where the trace fails. The chart is prepared at its birth and
the actual flow carries its estimates to the terminal time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace RicciFlow.Book.NeckTrace

universe u

/-- On a compact outer terminal ball the scalar is between 4P/9 and 4P.
For each requested order, sufficiently accurate late cap charts and ordinary
cutoff records give a bound on each derivative throughout the inner ball.
The uniform constants precede the history, its mark, its time, and P. -/
theorem terminal_derivatives_across_cutoffs (N : ℕ) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (C : ℝ≥0) (phi : ℝ → ℝ) (adm : AdmissiblePinchingFunction phi)
    (a₀ : ℝ) (ha₀ : 0 < a₀) :
    ∃ (D acc δ₀ μ Pmin : ℝ) (order : ℕ) (bound : ℕ → ℝ),
      0 < acc ∧ 0 < δ₀ ∧ 0 < μ ∧
      ∀ (H : ObservedHistory.{u}) (last : Fin (H.eventCount + 1)) {T : ℝ}
        (G : (H.stage last).IncomingSlab (H.time last) T) (L : G.TerminalLimitMetric)
        (x : G.terminalRegularOpen) (q P : ℝ) (hP : 1 ≤ P),
      1 ≤ T → 0 < q → q ≤ μ * P → Pmin ≤ P →
      G.flow.base.metric (H.time last) = H.initialMetric last →
      (∀ y, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
      (∀ j : Fin H.eventCount, j.succ ≤ last → PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ)) phi) →
      PhiAlmostNonnegative G.flow (Ico (H.time last) T) phi →
      (∀ j : Fin H.eventCount, j.succ ≤ last →
        ∀ y : (H.stage j.castSucc).Carrier, ∀ v ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q < (H.event j).incoming.flow.scalar v y →
          |derivWithin (fun t => (H.event j).incoming.flow.scalar t y) (Iic v) v| ≤
            C * (H.event j).incoming.flow.scalar v y ^ 2) →
      (∀ y : (H.stage last).Carrier, ∀ v ∈ Ioo (H.time last) T, q < G.flow.scalar v y →
        |derivWithin (fun t => G.flow.scalar t y) (Iic v) v| ≤ C * G.flow.scalar v y ^ 2) →
      (∀ y ∈ riemannianClosedBallOf L.metric x ((a + a) / Real.sqrt (3 * P)),
        4 * P / 9 ≤ metricScalarAt L.metric y ∧ metricScalarAt L.metric y ≤ 4 * P) →
      IsCompact (riemannianClosedBallOf L.metric x ((a + a) / Real.sqrt (3 * P))) →
      ∀ (ambient : CutoffParameters)
        (records : ∀ j : Fin H.eventCount, GeometricCutoffRecord H j ambient),
      (∀ j : Fin H.eventCount, T - 1 < H.time j.succ → j.succ ≤ last →
        ∀ b, (records j).delta b ≤ δ₀) →
      ∀ (p : CutoffParameters) (recent : ∀ j : Fin H.eventCount, T - 1 < H.time j.succ →
        GeometricCutoffRecord H j p), D ≤ p.modelRadius → p.modelAccuracy ≤ acc →
      order ≤ p.modelOrder → (∀ j hj b, ((recent j hj).static b).hasCanonicalWindow) →
      ∀ y ∈ riemannianClosedBallOf L.metric x (a / Real.sqrt (3 * P)), ∀ m ≤ N,
        curvDerivNorm m (scaleMetric (3 * P) (by linarith) L.metric) y ≤ bound m := by
  let eps : ℝ := 1 / 1000
  let rcap := 10 * (StandardCap.transitionEnd + 1002)
  let D := 100 * (rcap + 1000)
  have rlarge : StandardCap.transitionEnd + eps⁻¹ + 1 < rcap := by
    dsimp [eps, rcap]; norm_num; linarith [StandardCap.transitionEnd_pos]
  have fits : 64 * (rcap + eps⁻¹) < D := by
    dsimp [D, rcap, eps]; norm_num; linarith [StandardCap.transitionEnd_pos]
  obtain ⟨C₀,η,accuracy,δ₀,Bcap,hC₀,_,hη,hacc,accHalf,hδ,jets⟩ :=
    terminal_jets_of_independent_birth_chart.{u} N D rcap eps C (by norm_num [eps])
      le_rfl rlarge fits
  have modelLarge : StandardCap.transitionEnd < D := by
    dsimp [D, rcap]; linarith [StandardCap.transitionEnd_pos]
  obtain ⟨ε,heps,positive⟩ :=
    exists_presented_cap_scalar_lower_bound_of_canonical_window_core.{u} D modelLarge
  obtain ⟨B,hB,birth⟩ := comparable_cap_at_birth.{u}
  let μ := min (1/3 : ℝ) (2*C₀/(5*B))
  let θ := min (theta C) (η/4)
  let K := 4 * Real.sqrt 3 * (1 + phi 4 + phi 0)
  let shi := fun m => shiLocalUniformBound 3 m (K * (θ / 4))
    (((a / 2) / (4 * Real.exp (9 * K * θ))) * Real.sqrt K /
      (4 * Real.exp (9 * K * (θ / 4)))) * K / Real.sqrt (θ / 4) ^ m
  refine ⟨D+1,min accuracy ε,δ₀,μ,5*B/(2*a₀),max ⌈eps⁻¹⌉₊ N + 2,
    fun m => max (shi m) (Real.sqrt ((4:ℝ)^(m+2)*Bcap)),lt_min hacc heps,hδ,
    lt_min (by norm_num) (by positivity),?_⟩
  intro H last T G L x q P hP Tlate hq small large initial fixed lower pin pinLast
    deriv final heights compact ambient records ok p recent domain accuracy' order canonical
  have pos : 0 < P := zero_lt_one.trans_le hP
  have threshold : q ≤ P / 3 := by
    have mm : μ ≤ 1/3 := min_le_left _ _
    linarith [mul_le_mul_of_nonneg_right mm pos.le]
  have μsmall : q ≤ (2*C₀/(5*B))*P :=
    small.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) pos.le)
  have ⟨θpos,quarter,budget,_⟩ := window_budget (T := T) C pos
  have θlo : 0 < θ := lt_min θpos (by positivity)
  have θhi : θ ≤ theta C := min_le_left _ _
  have safe : 6 * (C:ℝ) * θ ≤ 1 :=
    (mul_le_mul_of_nonneg_left θhi (by positivity)).trans budget
  have duration : θ / (3*P) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨first,rise,early,cross⟩ := stage_at_bottom H last
    (show 0 ≤ T - θ / (3*P) by linarith)
  have recentEvent (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last) :
      T - 1 < H.time j.succ := by linarith [cross j hf hl]
  let R := riemannianClosedBallOf L.metric x ((a+a)/Real.sqrt (3*P))
  have room : D ≤ p.modelRadius := by linarith
  have enough : 2 ≤ p.modelOrder := by omega
  have epsOK : p.modelAccuracy ≤ ε := accuracy'.trans (min_le_right _ _)
  have acOK := accuracy'.trans (min_le_left accuracy ε)
  obtain fork := H.backward_traces_on_set_or_recent_presented_cap first last rise G L initial R
    hq (show q ≤ 3*P by linarith) (θhi.trans quarter) safe cross
    (fun y hy => ((heights y hy).2).trans (by linarith))
    (fun j _ hl => deriv j hl) (fun y _ => final y)
    (fun j hf hl => (recent j (recentEvent j hf hl)).old_eq_retained)
    (fun j hf hl => (recent j (recentEvent j hf hl)).static)
    (fun j hf hl b v => positive _ room epsOK enough _
      (canonical j (recentEvent j hf hl) b) v)
  rcases fork with traces | ⟨y,hy,j,hf,hl,path,b,v,_,_,born,_,capScale,_,young,_⟩
  · have out := H.curvDerivNorm_scaleMetric_terminal_le_on_closedBall_of_backwardPointTrace
      first last rise G L initial x ha.le ha hq (show q ≤ 3*P by linarith)
      (show 1 ≤ 3*P by linarith) θlo compact adm (fun k _ hk => deriv k hk)
      (fun y _ => final y) (fun k _ hk => pin k hk) pinLast
      (fun y hy => (heights y hy).2.trans (by linarith)) traces early safe
    exact fun y hy m _ => (out y hy m).trans (le_max_left _ _)
  · let S := (recent j (recentEvent j hf hl)).static b
    have chart := canonical j (recentEvent j hf hl) b
    obtain ⟨bhigh,bound⟩ := birth H j last hl G L initial y path q P θ C hq threshold pos
      (heights y hy).1 safe (cross j hf hl).le (fun k _ hk => deriv k hk) (final y.val)
      S chart (modelLarge.trans_le room) (acOK.trans accHalf) enough v born
    have scale : 2*P/5 ≤ B * S.neck.scale := bhigh.le.trans bound
    have qcap : q ≤ C₀ * S.neck.scale := by
      have rearr : (2*C₀/(5*B))*P = (2*P/5)*C₀/B := by ring
      rw [rearr] at μsmall
      apply μsmall.trans
      rw [div_le_iff₀ hB]
      nlinarith only [mul_le_mul_of_nonneg_right scale hC₀.le]
    have acap : 1 ≤ a₀ * S.neck.scale := by
      have size := (div_le_iff₀ (by positivity : 0 < 2*a₀)).mp large
      have prod := mul_le_mul_of_nonneg_right scale ha₀.le
      nlinarith only [size,prod,hB]
    have since (k : Fin H.eventCount) (hk : j.succ ≤ k.castSucc) : first ≤ k.castSucc :=
      hf.trans (j.castSucc_lt_succ.le.trans hk)
    have near : riemannianEDistOf L.metric y x ≤ ENNReal.ofReal ((a+a)/Real.sqrt (3*P)) := by
      rw [riemannianEDistOf_comm]
      exact hy
    have age : S.neck.scale * (T - H.time j.succ) ≤ η := by
      have mini : θ ≤ η / 4 := min_le_right _ _
      linarith only [show S.neck.scale * (T - H.time j.succ) < 4*θ from young,mini]
    have cap := jets H j last hl T G L initial ambient records p b S chart domain order
      acOK q a₀ hq qcap acap fixed lower (fun k hk kl => ok k (recentEvent k (since k hk) kl) kl)
      (fun k _ kl => deriv k kl) final age v y path born (3*P) 4 (a+a) a
      (by positivity) (by norm_num) capScale.le (by positivity) ha.le x near
      (by norm_num [rcap]; linarith [StandardCap.transitionEnd_pos])
    exact fun z hz m hm => (cap z hz m hm).2.trans (le_max_right _ _)

end RicciFlow.Book.NeckTrace

/-!
# The same terminal derivatives in endpoint length units
-/
noncomputable section
set_option autoImplicit false

open Set DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Book.NeckTrace

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]

/-- The pointwise curvature derivative of a metric divided by the square of
a positive length is the physical norm times the (m+2)-nd length power. -/
theorem derivative_in_distance_units (g : SmoothRiemannianMetric ThreeModel M)
    (z : M) {ℓ : ℝ} (hℓ : 0 < ℓ) (m : ℕ) :
    curvDerivNorm m (scaleMetric (ℓ ^ 2)⁻¹ (by positivity) g) z =
      ℓ ^ (m+2) * curvDerivNorm m g z := by
  rw [curvDerivNorm_scaleMetric, Real.sqrt_inv, Real.sqrt_sq hℓ.le]
  simp [div_eq_mul_inv, pow_add, mul_comm]

/-- If Pℓ² ≤ 4A, the fixed test radius a/(2√(3A)) in distance units
fits inside the ball for local regularity in the 3P curvature units. -/
theorem derivatives_on_fixed_distance_ball (g : SmoothRiemannianMetric ThreeModel M)
    (z : M) {ℓ P A a : ℝ} (hℓ : 0 < ℓ) (hP : 0 < P) (hA : 0 < A) (ha : 0 < a)
    (height : P * ℓ ^ 2 ≤ 4 * A) (m : ℕ) {bound : ℝ}
    (jets : ∀ y ∈ riemannianClosedBallOf g z (a / Real.sqrt (3 * P)),
      curvDerivNorm m (scaleMetric (3 * P) (by positivity) g) y ≤ bound) :
    ∀ y ∈ riemannianClosedBallOf (scaleMetric (ℓ ^ 2)⁻¹ (by positivity) g) z
      (a / (2 * Real.sqrt (3 * A))),
      curvDerivNorm m (scaleMetric (ℓ ^ 2)⁻¹ (by positivity) g) y ≤
        max bound 0 * (2 * Real.sqrt (3 * A)) ^ (m+2) := by
  have Qpos : 0 < 3*P := by positivity
  have apos : 0 < 3*A := by positivity
  have unit : Real.sqrt (3*P) * ℓ ≤ 2 * Real.sqrt (3*A) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt Qpos.le, mul_pow, Real.sq_sqrt apos.le]
    linarith
  have room : ℓ * (a / (2 * Real.sqrt (3*A))) ≤ a / Real.sqrt (3*P) := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right unit ha.le]
  intro y hy
  have eq : Real.sqrt ((ℓ^2)⁻¹) * (ℓ * (a/(2 * Real.sqrt (3*A)))) =
      a/(2 * Real.sqrt (3*A)) := by
    rw [Real.sqrt_inv, Real.sqrt_sq hℓ.le, ← mul_assoc, inv_mul_cancel₀ hℓ.ne', one_mul]
  rw [← eq, riemannianClosedBallOf_scaleMetric] at hy
  have h := jets y (hy.trans (ENNReal.ofReal_le_ofReal room))
  rw [curvDerivNorm_scaleMetric, div_le_iff₀ (by positivity)] at h
  rw [derivative_in_distance_units g y hℓ m]
  calc ℓ ^ (m+2) * curvDerivNorm m g y
      ≤ ℓ ^ (m+2) * (max bound 0 * ((3*P) * Real.sqrt (3*P)^m)) :=
        mul_le_mul_of_nonneg_left
          (h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (by positivity)
    _ = max bound 0 * (Real.sqrt (3*P) * ℓ) ^ (m+2) := by
      simp only [mul_pow, pow_add, Real.sq_sqrt Qpos.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) unit _) (le_max_right _ _)

omit [T2Space M] in
/-- In a metric normalized by Q, the failed point lies in the closed 2a-ball
and the test point in the closed a-ball. Rescaling this very metric by S/Q
at most four puts the two points within 6a in the cap units. -/
theorem cap_chart_reach (g : SmoothRiemannianMetric ThreeModel M) (z y w : M)
    {a ratio : ℝ} (ha : 0 < a) (hRatio : 0 < ratio) (relative : ratio ≤ 4)
    (birth : y ∈ riemannianClosedBallOf g z (2 * a))
    (test : w ∈ riemannianClosedBallOf g z a) :
    w ∈ riemannianClosedBallOf (scaleMetric ratio hRatio g) y (6 * a) := by
  have other : z ∈ riemannianClosedBallOf g y (2 * a) := by
    change riemannianEDistOf g y z ≤ _
    rw [riemannianEDistOf_comm]
    exact birth
  have original : w ∈ riemannianClosedBallOf g y (3 * a) :=
    riemannianClosedBallOf_subset_of_add_radius_le g (by positivity) ha.le (by linarith) other test
  have scaled : w ∈ riemannianClosedBallOf (scaleMetric ratio hRatio g) y
      (Real.sqrt ratio * (3 * a)) := by
    rwa [riemannianClosedBallOf_scaleMetric]
  have stretch : Real.sqrt ratio ≤ 2 := by
    calc Real.sqrt ratio ≤ Real.sqrt 4 := Real.sqrt_le_sqrt relative
      _ = 2 := by norm_num
  apply scaled.trans (ENNReal.ofReal_le_ofReal ?_)
  nlinarith [mul_le_mul_of_nonneg_right stretch ha.le]

end RicciFlow.Book.NeckTrace

/-!
# A second pointed smooth patch on the original terminal stages

A uniform comparison radius need not exhaust a complete limit. Compact
closed balls at every strictly smaller radius, and target-ball capture,
are part of the conclusion. The moving marks retain their scalar limit.
-/
set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open RicciFlow.Book.NeckVolume
open scoped Topology Manifold ContDiff ENNReal

namespace RicciFlow.Book.NeckTrace
universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- A single patch with genuine smooth metric convergence on compact subsets,
a marked scalar, proper smaller balls and capture on the original targets. -/
def SecondLimit (X : PointedRiemannianSeq.{u, 0, 0} ThreeModel) (b A : ℝ) : Prop :=
  ∃ (f : ℕ → ℕ), StrictMono f ∧ ∃ (L : PointedRiemannianManifold.{u, 0, 0} ThreeModel)
    (maps : PointedRiemannianConvergenceMaps X L f) (data : MetricConvergenceData maps),
    (∀ k, data.domain k = CanonicalMetricCompactness.canonicalSourceData maps k) ∧
    metricScalarAt L.metric L.basepoint = A ∧
    (∀ x : L.M, metricAlgebraicCurvatureTensorAt L.metric x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := ThreeModel)) ∧
    (∀ y : L.M, riemannianEDistOf L.metric L.basepoint y < ENNReal.ofReal b) ∧
    (∀ s : ℝ, 0 ≤ s → s < b → IsCompact (riemannianClosedBallOf L.metric L.basepoint s)) ∧
    (∀ s : ℝ, 0 < s → s < b → ∀ᶠ k in atTop,
      riemannianClosedBallOf (X.obj (f k)).metric (X.obj (f k)).basepoint s ⊆ maps.target k)

/-- Pick a common volume-test radius for every center of a smaller closed
ball. The curvature-scale constraint is part of the local compactness
interface and is achieved by shrinking this one radius. -/
theorem compactness_volume_test {b r R C : ℝ} (hr : 0 < r) (gap : r < R) (endcap : R < b)
    (hC : 0 ≤ C) : ∃ a : ℝ, 0 < a ∧ r + a ≤ R ∧ a ≤ b ∧ a ^ 4 * C ^ 2 ≤ 1 := by
  let a := min (R-r) (1/(1+C))
  have pos : 0 < a := lt_min (sub_pos.mpr gap) (by positivity)
  have small : a ≤ 1/(1+C) := min_le_right _ _
  have unit := (le_div_iff₀ (by positivity : 0 < 1+C)).mp small
  have size : a ≤ 1 := by nlinarith [mul_nonneg pos.le hC]
  have curved : a^2*C ≤ 1 := by
    have ac : a*C ≤ 1 := by linarith only [unit, mul_add a 1 C, mul_one a, pos]
    calc a^2*C = a*(a*C) := by ring
      _ ≤ 1*1 := mul_le_mul size ac (mul_nonneg pos.le hC) zero_le_one
      _ = 1 := one_mul _
  have raised := pow_le_pow_left₀ (mul_nonneg (sq_nonneg a) hC) curved 2
  have bounds : a ≤ R-r := min_le_left _ _
  exact ⟨a,pos,by linarith,by linarith,by nlinarith only [raised]⟩

/-- Bounds for each derivative order may begin on a different row. Local
Cheeger–Gromov compactness takes one subsequence for all of them. -/
theorem second_limit_of_terminal_bounds (X : PointedRiemannianSeq.{u, 0, 0} ThreeModel)
    {b A κ : ℝ} (hb : 0 < b) (hκ : 0 < κ)
    (compact : ∀ n s, IsCompact (riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint s))
    (jets : ∀ m : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      ∀ y ∈ riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint b,
        curvDerivNorm m (X.obj n).metric y ≤ K)
    (volumes : ∀ᶠ n in atTop, VolumeTests (X.obj n).metric (X.obj n).basepoint b b κ)
    (scalar : Tendsto (fun n => metricScalarAt (X.obj n).metric (X.obj n).basepoint) atTop (𝓝 A))
    (Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n) (grow : Tendsto Q atTop atTop)
    (phi : ℝ → ℝ) (adm : AdmissiblePinchingFunction phi)
    (pin : ∀ n (y : (X.obj n).M), curvatureOperatorLowerBoundAt (X.obj n).metric y
      (metricAlgebraicCurvatureTensorAt (X.obj n).metric y)
      (rescalePinchingFunction (Q n) phi (metricScalarAt (X.obj n).metric y))) :
    SecondLimit X b A := by
  have gvol : ∀ r R : ℝ, 0 < r → r < R → R < b → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ' : ℝ, 0 < a ∧ 0 < κ' ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
        ∀ᶠ n in atTop, ∀ x ∈ riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint r,
          ENNReal.ofReal (κ' * a ^ Module.finrank ℝ ThreeSpace) ≤
            Integral.Measure.riemannianVolumeMeasure ThreeModel (X.obj n).M (X.obj n).metric
              (riemannianBallOf (X.obj n).metric x a) := by
    intro r R hr hR hend C hC
    obtain ⟨a,ha,add,cap,control⟩ := compactness_volume_test hr hR hend hC
    refine ⟨a,κ,ha,hκ,add,control,?_⟩
    filter_upwards [volumes] with n V
    intro x hx
    have inside : x ∈ riemannianBallOf (X.obj n).metric (X.obj n).basepoint b :=
      hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hb).mpr (hR.trans hend))
    simpa only [show Module.finrank ℝ ThreeSpace = 3 by simp [ThreeSpace]] using V x inside a ha cap
  obtain ⟨f,hf,r,hr,rises,L,F,C,canonical,radial,proper,capture,_⟩ :=
    exists_pointed_convergence_with_uniform_metric_bounds_on_base_components X hb
      (fun s _ _ => .of_forall (fun n => compact n s)) (fun s _ hs m => by
        obtain ⟨K,hK,estimate⟩ := jets m
        refine ⟨K,hK,?_⟩
        filter_upwards [estimate] with n H
        exact fun y hy => H y (hy.trans (ENNReal.ofReal_le_ofReal hs.le))) gvol
  let U := fun i => connectedComponentOpen (I := ThreeModel) (X.obj i).basepoint
  let hp := fun i => (mem_connectedComponent : (X.obj i).basepoint ∈ U i)
  let maps := F.liftTargetOpen U hp
  have base :=
    PDE.RicciFlow.Perelman.KappaSolutions.pointedScalar_tendsto_of_metricCG_canonical_domains
      C canonical L.basepoint
  have agrees : Tendsto (fun k => metricScalarAt (X.obj (f k)).metric (maps.map k L.basepoint))
      atTop (𝓝 A) := by
    apply (scalar.comp hf.tendsto_atTop).congr
    intro k
    change metricScalarAt _ _ = metricScalarAt _ (maps.map k L.basepoint)
    exact congrArg (metricScalarAt (X.obj (f k)).metric)
      (show maps.map k L.basepoint = (X.obj (f k)).basepoint from maps.basepoint_map k).symm
  have sign := curvatureOperator_nonnegative_of_pointed_admissible_pinching_eventually
    C canonical adm Q hQ (grow.comp hf.tendsto_atTop) (.of_forall (fun k => pin (f k)))
  refine ⟨f,hf,L,maps,C,canonical,tendsto_nhds_unique base agrees,sign,radial,proper,?_⟩
  intro s _ hs
  filter_upwards [(tendsto_order.mp rises).1 s hs] with k hk
  exact fun y hy => capture k (hy.trans (ENNReal.ofReal_le_ofReal hk.le))

end RicciFlow.Book.NeckTrace

/-!
# Obtain the limiting patch directly from closed physical stages
-/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Perelman DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open RicciFlow.Book.NeckVolume
open scoped Topology Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Book.NeckTrace

universe u

/-- The second pointed sequence consists of the actual closed stages with
their original marks and the metric divided by the square of the chosen length. -/
def endpointStages (S : ℕ → OrientedThreeStage.{u}) (g : ∀ n, (S n).Metric)
    (z : ∀ n, (S n).Carrier) (ℓ : ℕ → ℝ) (hℓ : ∀ n, 0 < ℓ n) :
    PointedRiemannianSeq.{u, 0, 0} ThreeModel where
  obj n := { M := (S n).Carrier, basepoint := z n,
             metric := scaleMetric ((ℓ n) ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos (hℓ n))) (g n) }

/-- The input volume lower bound is in physical units. The scalar and the
curvature operator of the limit refer to its own smooth metric. -/
theorem second_limit_of_closed_stages (S : ℕ → OrientedThreeStage.{u}) (g : ∀ n, (S n).Metric)
    (z : ∀ n, (S n).Carrier) (ℓ : ℕ → ℝ) (hℓ : ∀ n, 0 < ℓ n)
    (shrinks : Tendsto ℓ atTop (𝓝 0)) {b A κ : ℝ} (hb : 0 < b) (hκ : 0 < κ)
    (physical : Tendsto (fun n => metricScalarAt (g n) (z n) * (ℓ n) ^ 2) atTop (𝓝 A))
    (vol : ∀ᶠ n in atTop, VolumeTests (g n) (z n) (ℓ n * b) (ℓ n * b) κ)
    (phi : ℝ → ℝ) (adm : AdmissiblePinchingFunction phi)
    (pin : ∀ n y, curvatureOperatorLowerBoundAt (g n) y (metricAlgebraicCurvatureTensorAt (g n) y)
      (phi (metricScalarAt (g n) y)))
    (jets : ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      let hat := scaleMetric ((ℓ n) ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos (hℓ n))) (g n)
      ∀ y ∈ riemannianClosedBallOf hat (z n) b, curvDerivNorm m hat y ≤ B) :
    SecondLimit (endpointStages S g z ℓ hℓ) b A := by
  let X := endpointStages S g z ℓ hℓ
  let Q := fun n => ((ℓ n) ^ 2)⁻¹
  have pos (n : ℕ) : 0 < Q n := inv_pos.mpr (sq_pos_of_pos (hℓ n))
  have full (n : ℕ) (s : ℝ) :
      IsCompact (riemannianClosedBallOf (scaleMetric (Q n) (pos n) (g n)) (z n) s) :=
    (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _).isCompact
  have sq : Tendsto (fun n => (ℓ n) ^ 2) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using shrinks.pow 2,
      .of_forall (fun n => sq_pos_of_pos (hℓ n))⟩
  refine second_limit_of_terminal_bounds X hb hκ full jets ?_ ?_ Q pos
    (tendsto_inv_nhdsGT_zero.comp sq) phi adm ?_
  · filter_upwards [vol] with n test
    have rule := (volume_tests_scale (g n) (z n) (pos n) hκ.le).mpr test
    have same : Real.sqrt (Q n) * (ℓ n * b) = b := by
      dsimp only [Q]
      rw [Real.sqrt_inv, Real.sqrt_sq (hℓ n).le, ← mul_assoc, inv_mul_cancel₀ (hℓ n).ne', one_mul]
    rwa [same] at rule
  · apply physical.congr (fun n => ?_)
    change _ = metricScalarAt (scaleMetric (Q n) (pos n) (g n)) (z n)
    rw [metricScalarAt_scaleMetric]
    simp [Q, mul_comm]
  · change ∀ (n : ℕ) (y : (S n).Carrier),
      curvatureOperatorLowerBoundAt (scaleMetric (Q n) (pos n) (g n)) y
        (metricAlgebraicCurvatureTensorAt (scaleMetric (Q n) (pos n) (g n)) y)
        (rescalePinchingFunction (Q n) phi (metricScalarAt (scaleMetric (Q n) (pos n) (g n)) y))
    intro n y
    rw [curvatureOperatorLowerBoundAt_scaleMetric_iff, metricScalarAt_scaleMetric]
    unfold rescalePinchingFunction
    simp only [mul_inv_cancel_left₀ (pos n).ne']
    exact pin n y

end RicciFlow.Book.NeckTrace

noncomputable section
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open Set Filter GC.LongTime GC.LongTime.Ch12 RicciFlow.Book.CanonicalRadius
open scoped Topology Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Book.SurgeryJets

universe u

set_option maxHeartbeats 1000000 in
/-- A requested derivative order fixes one threshold time and one set of
uniform bounds. The ball and every curvature derivative are measured on the
actual closed surgery stage at the observation time. The tests on P and q/P
hold along the moving-mark sequence. -/
theorem regular_stage_curvature_derivatives {P₀ : OrientedThreeStage.{u}} {g₀ : P₀.Metric}
    {Fs : GC.Interface.RawSurgery P₀ g₀} {δ : ℝ → ℝ}
    (Hp : GC.LongTime.AnalyticSurgeryProfile Fs δ) (Ctime : ℝ≥0) (hP2 : P2_O2 Hp Ctime)
    (hP5 : P5_O3 Hp) (accuracy : Tendsto δ atTop (𝓝 0)) (N : ℕ) :
    ∃ T₀ μ Pmin : ℝ, 0 < μ ∧ ∃ bound : ℕ → ℝ,
      ∀ (s : RegularSlice Fs.observation), T₀ ≤ s.time → ∀ z : s.stage.Carrier,
      let g := (sliceSlabR_O3 Fs s).flow.base.metric s.time
      let P := metricScalarAt g z
      ∀ (hP : 1 ≤ P), (Hp.parameters.neckRadius s.time ^ 2)⁻¹ ≤ μ * P → Pmin ≤ P →
      ∀ y ∈ riemannianClosedBallOf g z ((1 / (4 * Hp.C2)) / Real.sqrt (3 * P)), ∀ m ≤ N,
        curvDerivNorm m (scaleMetric (3*P) (by linarith) g) y ≤ bound m := by
  obtain ⟨phi,adm,pin⟩ := slice_pinching_O3 Hp
  obtain ⟨a₀,ha₀,starts⟩ := exists_a0_slice_S53 g₀ Fs
  let a := 1 / (4*Hp.C2)
  have cpos := zero_lt_one.trans_le Hp.C2_ge_one
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith [Hp.C2_ge_one])
  obtain ⟨D,acc,δ₀,μ,Pmin,order,bound,hacc,hδ,hμ,out⟩ :=
    NeckTrace.terminal_derivatives_across_cutoffs.{u} N a ha ha1 Ctime phi adm a₀ ha₀
  obtain ⟨Trec,chart⟩ := hP5 D acc order hacc
  obtain ⟨Tcut,σ⟩ := eventually_atTop.mp (accuracy.eventually (eventually_lt_nhds hδ))
  refine ⟨max 0 (max Trec Tcut) + 1,min μ (1/4),Pmin,lt_min hμ (by norm_num),bound,?_⟩
  intro s late z g P hP ratio high
  let H := (sliceHistoryR_O3 Fs s).toHistory
  let last := Fin.last H.eventCount
  let S := sliceSlabR_O3 Fs s
  let G := S.restrictIncoming le_rfl S.lt le_rfl
  let L := S.endpointTerminalLimitMetric (H.stage last)
  let q := (Hp.parameters.neckRadius s.time ^ 2)⁻¹
  have region : (G.terminalRegularOpen : Set (H.stage last).Carrier) = univ := by
    change G.terminalRegularRegion = univ
    exact S.terminalRegularRegion_eq_univ _
  have full (y : s.stage.Carrier) : y ∈ G.terminalRegularOpen := by
    change y ∈ (G.terminalRegularOpen : Set (H.stage last).Carrier)
    rw [region]; exact mem_univ _
  let x : G.terminalRegularOpen := ⟨z,full z⟩
  let _ : CompactSpace G.terminalRegularOpen := isCompact_iff_compactSpace.mp (region ▸ isCompact_univ)
  have pos : 0 < P := zero_lt_one.trans_le hP
  have qpos : 0 < q := inv_pos.mpr (sq_pos_of_pos (Hp.parameters.neckRadius_pos _ s.positive.le))
  have lowQ : q ≤ μ*P := ratio.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) pos.le)
  have q4 : q ≤ (1/4:ℝ)*P := ratio.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) pos.le)
  have grad : gradientAbove g q Hp.C2 := fun y hy v => (sliceSlab_canonical_O3 Hp s y hy).choose.gradient v
  have sqrtPos := Real.sqrt_pos.mpr pos
  have sqrt3 : Real.sqrt P ≤ Real.sqrt (3*P) := Real.sqrt_le_sqrt (by linarith)
  have reserve : (a+a)/Real.sqrt (3*P) ≤ 1/(Hp.C2*Real.sqrt P) := by
    apply (div_le_div_of_nonneg_left (add_nonneg ha.le ha.le) sqrtPos sqrt3).trans
    dsimp only [a]
    rw [div_le_div_iff₀ sqrtPos (mul_pos cpos sqrtPos)]
    field_simp
    nlinarith [mul_pos cpos sqrtPos]
  have heights (y) (hy : y ∈ riemannianClosedBallOf L.metric x ((a+a)/Real.sqrt (3*P))) :
      4 * P / 9 ≤ metricScalarAt L.metric y ∧ metricScalarAt L.metric y ≤ 4 * P := by
    change riemannianEDistOf _ x y ≤ _ at hy
    rw [S.riemannianEDistOf_endpointTerminalLimitMetric] at hy
    have hz := high_curvature_core g qpos cpos grad (x := z) (by change 9*q/4 < P; linarith)
      (y := y.val) (hy.trans (ENNReal.ofReal_le_ofReal reserve))
    rw [show metricScalarAt L.metric y = metricScalarAt g y.val from
      RicciFlow.Book.ConeMark.actual_terminal_scalar S y]
    exact hz
  have T1 : 1 ≤ s.time := by linarith [le_max_left 0 (max Trec Tcut)]
  have τrec : Trec ≤ s.time - 1 := by linarith [le_max_left Trec Tcut, le_max_right 0 (max Trec Tcut)]
  have τcut : Tcut ≤ s.time - 1 := by linarith [le_max_right Trec Tcut, le_max_right 0 (max Trec Tcut)]
  let H₀ := Fs.tower.history (sliceIndexR_O3 Fs s)
  let k₀ := sliceStageR_O3 Fs s
  let records (j : Fin H.eventCount) : GeometricCutoffRecord H j Hp.parameters :=
    H₀.geometricCutoffRecordOfPrefix k₀ (Hp.records _ (Fin.castLE (Nat.le_of_lt_succ k₀.isLt) j))
  obtain ⟨p,_,_,_,big,accurate,enough,recs,canonical⟩ := chart (sliceIndexR_O3 Fs s)
  let recent (j : Fin H.eventCount) (hj : s.time-1 < H.time j.succ) : GeometricCutoffRecord H j p :=
    H₀.geometricCutoffRecordOfPrefix k₀ (recs (Fin.castLE (Nat.le_of_lt_succ k₀.isLt) j)
      (τrec.trans hj.le))
  have tiny (j : Fin H.eventCount) (hj : s.time-1 < H.time j.succ) (b) : (records j).delta b ≤ δ₀ := by
    apply ((records j).delta_le b).trans
    rw [Hp.accuracy_eq]
    exact (σ _ (τcut.trans hj.le)).le
  have geometric := out H last G L x q P hP T1 qpos lowQ high (sliceSlabR_initial_O3 Fs s)
    (starts s).1 (starts s).2 (fun j _ => (pin s).1 j) (pin s).2.2
    (fun j _ => sliceHistory_eventSlabsDerivative_O3 Hp s Ctime q hP2 le_rfl j (Fin.castSucc_lt_last j))
    (fun y v hv hq => sliceSlab_derivative_O3 Hp s Ctime q hP2 le_rfl y v hv hq)
    heights ((Geometry.Metric.isClosed_riemannianClosedBallOf L.metric x _).isCompact)
    Hp.parameters records (fun j hj _ => tiny j hj) p recent big accurate enough (fun j hj b => canonical _ _ b)
  intro y hy m hm
  let w : G.terminalRegularOpen := ⟨y, full y⟩
  have hw : w ∈ riemannianClosedBallOf L.metric x (a / Real.sqrt (3*P)) := by
    change riemannianEDistOf _ x w ≤ _
    rw [S.riemannianEDistOf_endpointTerminalLimitMetric]
    exact hy
  have out := geometric w hw m hm
  rw [curvDerivNorm_scaleMetric] at out ⊢
  change curvDerivNorm m (g.restrictOpen G.terminalRegularOpen) w / _ ≤ _ at out
  rw [curvDerivNorm_restrictOpen] at out
  exact out

end RicciFlow.Book.SurgeryJets

namespace RicciFlow.Book.ConeMark

universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

private local instance {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) :
    SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel G.terminalRegularOpen.isOpen)




/-- On a fixed positive-radius ball in distance units, the terminal stages have
uniform curvature derivative bounds of every fixed finite order. The comparison
at an inserted cap allows this conclusion on every sufficiently large row. -/
theorem curvature_derivatives_from_regular_surgery_slices {P₀ : OrientedThreeStage.{u}} {g₀ : P₀.Metric}
    {Fs : GC.Interface.RawSurgery P₀ g₀} {δ : ℝ → ℝ}
    (Hp : GC.LongTime.AnalyticSurgeryProfile Fs δ) (Ctime : ℝ≥0) (hP2 : P2_O2 Hp Ctime)
    (hP5 : P5_O3 Hp) (accuracy : Tendsto δ atTop (𝓝 0))
    (sl : ℕ → RegularSlice Fs.observation)
    (x : ∀ i, ((sliceSlabR_O3 Fs (sl i)).restrictIncoming le_rfl (sliceSlabR_O3 Fs (sl i)).lt le_rfl).terminalRegularOpen)
    (hQ : ∀ i, 1 ≤ (sliceSlabR_O3 Fs (sl i)).flow.scalar (sl i).time (x i).val)
    (hqQ : ∀ i, (Hp.parameters.neckRadius (sl i).time ^ 2)⁻¹ ≤ (sliceSlabR_O3 Fs (sl i)).flow.scalar (sl i).time (x i).val)
    (hqlim : Tendsto (fun i => (Hp.parameters.neckRadius (sl i).time ^ 2)⁻¹ / (sliceSlabR_O3 Fs (sl i)).flow.scalar (sl i).time (x i).val) atTop (𝓝 0))
    {alpha : ℝ} (halpha : 0 < alpha) (halpha1 : alpha < 1 / 2000000)
    (heps : 13000 * (13000 * Hp.epsilon) ≤
      min (neckModelTolerance (alpha / 26000)) ((alpha / 26000) / 64))
    {rho : ℝ} (hrho : 0 < rho) (f : ℕ → ℕ) (hf : StrictMono f)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrlim : Tendsto r atTop (𝓝 rho))
    (Pl : PointedRiemannianManifold.{u, 0, 0} ThreeModel)
    (F : PointedRiemannianConvergenceMaps
      (regularSequence Fs sl x hQ) Pl f)
    (M : MetricConvergenceData F)
    (hcanonical : ∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    (hradial : ∀ z : Pl.M, riemannianEDistOf Pl.metric Pl.basepoint z < ENNReal.ofReal rho)
    (hcompact : ∀ R : ℝ, 0 ≤ R → R < rho →
      IsCompact (riemannianClosedBallOf Pl.metric Pl.basepoint R))
    (hcapture : ∀ n, riemannianClosedBallOf
      (scaleMetric ((sliceSlabR_O3 Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((sliceSlabR_O3 Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistoryR_O3 Fs (sl (f n))).stage (Fin.last (sliceHistoryR_O3 Fs (sl (f n))).eventCount))).metric)
      (x (f n)) (r n) ⊆ F.target n)
    (hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y ∈ F.source n, ∀ v : TangentSpace ThreeModel y,
      (1 - ε) * Pl.metric.inner y v v ≤
        (scaleMetric ((sliceSlabR_O3 Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val)
          (zero_lt_one.trans_le (hQ (f n)))
          ((sliceSlabR_O3 Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistoryR_O3 Fs (sl (f n))).stage (Fin.last (sliceHistoryR_O3 Fs (sl (f n))).eventCount))).metric).inner (F.map n y)
          (mfderiv ThreeModel ThreeModel (F.map n) y v)
          (mfderiv ThreeModel ThreeModel (F.map n) y v))
    (z : ∀ n, ((sliceSlabR_O3 Fs (sl (f n))).restrictIncoming le_rfl (sliceSlabR_O3 Fs (sl (f n))).lt le_rfl).terminalRegularOpen)
    (hfinite : ∀ n, riemannianEDistOf
      (scaleMetric ((sliceSlabR_O3 Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((sliceSlabR_O3 Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistoryR_O3 Fs (sl (f n))).stage (Fin.last (sliceHistoryR_O3 Fs (sl (f n))).eventCount))).metric)
      (x (f n)) (z n) ≠ ⊤)
    (hdist : Tendsto (fun n => (riemannianEDistOf
      (scaleMetric ((sliceSlabR_O3 Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((sliceSlabR_O3 Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistoryR_O3 Fs (sl (f n))).stage (Fin.last (sliceHistoryR_O3 Fs (sl (f n))).eventCount))).metric)
      (x (f n)) (z n)).toReal) atTop (𝓝 rho))
    (hhigh : Tendsto (fun n => metricScalarAt
      ((sliceSlabR_O3 Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistoryR_O3 Fs (sl (f n))).stage (Fin.last (sliceHistoryR_O3 Fs (sl (f n))).eventCount))).metric (z n) /
        (sliceSlabR_O3 Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val) atTop atTop)
    (hQlim : Tendsto (fun n => (sliceSlabR_O3 Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val) atTop atTop)
    (hlate : Tendsto (fun i => (sl i).time) atTop atTop) :
    ∃ γ : ℝ → Pl.M, γ 0 = Pl.basepoint ∧ UnitRay Pl.metric γ rho ∧
      ∃ W : TopologicalSpace.Opens Pl.M,
      ∃ E : MarkedEnd (regularSequence Fs sl x hQ) f Pl F W γ rho ((1-alpha)/alpha^2),
        ∃ phi : ℝ → ℝ, AdmissiblePinchingFunction phi ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ ι : ℝ, 0 < ι ∧ PhysicalConclusion (regularPhysical Fs sl x hQ) (fun i => (sl i).time) E ∧
        let i := f ∘ E.rows
        let d := fun n => rho - E.times n
        let ℓ := fun n => (regularPhysical Fs sl x hQ).secondRadius (i n) (d n)
        Tendsto (fun n => (sliceSlabR_O3 Fs (sl (i n))).flow.scalar (sl (i n)).time
          (E.originalMark n).val * (ℓ n)^2) atTop (𝓝 E.scalarLimit) ∧
        (∀ᶠ n in atTop, riemannianClosedBallOf
          ((sliceSlabR_O3 Fs (sl (i n))).flow.base.metric (sl (i n)).time)
          (E.originalMark n).val (ℓ n/128) ⊆
          (fun y : W => (markMap (regularSequence Fs sl x hQ) f Pl F W (E.rows n) y).val) ''
            (riemannianClosedBallOf (Pl.metric.restrictOpen W) (E.marks n) (d n/8) ∩
              {y : W | (y : Pl.M) ∈ F.source (E.rows n)})) ∧
        (∀ᶠ n in atTop, VolumeTests ((sliceSlabR_O3 Fs (sl (i n))).flow.base.metric (sl (i n)).time)
          (E.originalMark n).val (ℓ n/(8*Real.sqrt E.scalarLimit))
          (ℓ n/(4*Real.sqrt E.scalarLimit)) κ) ∧
        (∀ᶠ n in atTop, let g := (sliceSlabR_O3 Fs (sl (i n))).flow.base.metric (sl (i n)).time
          let r := ℓ n / (64 * Hp.C2 * Real.sqrt E.scalarLimit)
          ∀ w ∈ riemannianBallOf g (E.originalMark n).val r,
            ENNReal.ofReal (ι * r) ≤ intrinsicInjectivityRadiusOf g (complete_closed_metric g) w) ∧
        let P := fun n => (sliceSlabR_O3 Fs (sl (i n))).flow.scalar (sl (i n)).time
          (E.originalMark n).val
        Tendsto (fun n => (NeckTrace.theta Ctime / (3 * P n)) / (ℓ n)^2) atTop
          (𝓝 (NeckTrace.theta Ctime / (3 * E.scalarLimit))) ∧
        Tendsto (fun n => (3 * P n + phi (12 * P n) + phi 0) * (ℓ n)^2)
          atTop (𝓝 (3 * E.scalarLimit)) ∧
        (∀ᶠ n in atTop, SurgeryNeckTrace.ObservedWindow Fs (sl (i n)) (E.originalMark n).val
          Hp.C2 Ctime phi ) ∧
        ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
          let g := (sliceSlabR_O3 Fs (sl (i n))).flow.base.metric (sl (i n)).time
          let hat := scaleMetric ((ℓ n)^2)⁻¹ (inv_pos.mpr (sq_pos_of_pos (div_pos
            (sub_pos.mpr (E.times n).2.2) (Real.sqrt_pos.mpr ((regularPhysical Fs sl x hQ).positive (i n)))))) g
          ∀ y ∈ riemannianClosedBallOf hat (E.originalMark n).val
            ((1/(4*Hp.C2))/(2*Real.sqrt (3*E.scalarLimit))), curvDerivNorm m hat y ≤ B := by
  obtain ⟨γ,hzero,hray,W,E,phi,adm,κ,hκ,ι,hι,physical,product,capture,vol,inj,clock,tensor,window⟩ :=
    backward_windows_from_regular_surgery_slices Hp Ctime hP2 hP5 sl x hQ hqQ hqlim halpha halpha1
      heps hrho f hf r hr hrlim Pl F M hcanonical hradial hcompact hcapture hlower z hfinite
      hdist hhigh hQlim hlate
  let D := regularPhysical Fs sl x hQ
  let i := f ∘ E.rows
  let d := fun n => rho - E.times n
  let ℓ := fun n => D.secondRadius (i n) (d n)
  let g := fun n => (sliceSlabR_O3 Fs (sl (i n))).flow.base.metric (sl (i n)).time
  let y := fun n => (E.originalMark n).val
  let P := fun n => metricScalarAt (g n) (y n)
  let Q := D.Q
  have source (n : ℕ) : metricScalarAt ((regularSequence Fs sl x hQ).obj (i n)).metric
      (E.originalMark n) = P n / Q (i n) := by
    rw [D.rescale,metricScalarAt_scaleMetric,← div_eq_inv_mul]
    exact congrArg (· / Q (i n)) (actual_terminal_scalar (sliceSlabR_O3 Fs (sl (i n)))
      (E.originalMark n))
  have ratio : Tendsto (fun n => P n / Q (i n)) atTop atTop := by
    apply height_tends_to_infinity E.positive (d := d) (fun n => sub_pos.mpr (E.times n).2.2)
    · simpa only [sub_self] using (tendsto_const_nhds (x := rho)).sub E.reaches
    · exact E.source_product.congr (fun n => congrArg (· * (d n)^2) (source n))
  have pgrow : Tendsto P atTop atTop := by
    apply tendsto_atTop_mono' _ _ ratio
    filter_upwards [ratio.eventually_gt_atTop 0] with n hn
    have hp : 0 < P n := (div_pos_iff_of_pos_right (D.positive _)).mp hn
    exact div_le_self hp.le (hQ _)
  refine ⟨γ,hzero,hray,W,E,phi,adm,κ,hκ,ι,hι,physical,product,capture,vol,inj,clock,tensor,window,?_⟩
  intro m
  obtain ⟨T₀,μ,Pmin,hμ,B,stage⟩ :=
    SurgeryJets.regular_stage_curvature_derivatives Hp Ctime hP2 hP5 accuracy m
  let a := 1/(4*Hp.C2)
  have positive := E.positive
  have cpos := zero_lt_one.trans_le Hp.C2_ge_one
  have apos : 0 < a := by dsimp [a]; positivity
  let K := max (B m) 0 * (2 * Real.sqrt (3*E.scalarLimit))^(m+2)
  refine ⟨K,by dsimp only [K]; positivity,?_⟩
  have late := (hlate.comp (hf.comp E.rows_strict).tendsto_atTop).eventually_ge_atTop T₀
  have size := product.eventually (eventually_lt_nhds
    (show E.scalarLimit < 4 * E.scalarLimit by linarith))
  filter_upwards [late,pgrow.eventually_ge_atTop 1,pgrow.eventually_ge_atTop Pmin,
    ratio.eventually_gt_atTop (1/μ),size] with n hn hp hmin height hsize
  have qlow : (Hp.parameters.neckRadius (sl (i n)).time ^ 2)⁻¹ ≤ μ*P n := by
    have larger := (div_lt_div_iff₀ hμ (D.positive (i n))).mp height
    have above : Q (i n) ≤ μ*P n := by linarith only [larger,mul_comm (P n) μ]
    exact (hqQ _).trans above
  have checked := stage _ hn (y n) hp qlow hmin
  exact NeckTrace.derivatives_on_fixed_distance_ball (g n) (y n) (physical.2.1 n)
    (zero_lt_one.trans_le hp) positive apos hsize.le m (fun y hy => checked y hy _ le_rfl)

end RicciFlow.Book.ConeMark

namespace RicciFlow.Book.ConeMark

universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

private local instance {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) :
    SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel G.terminalRegularOpen.isOpen)




/-- At the second length scale the original closed stages have a genuine smooth
pointed subsequential limit on a fixed open patch. Its marked scalar is A>0,
its curvature operator is nonnegative, and all smaller target balls are captured. -/
theorem second_limit_from_regular_surgery_slices {P₀ : OrientedThreeStage.{u}} {g₀ : P₀.Metric}
    {Fs : GC.Interface.RawSurgery P₀ g₀} {δ : ℝ → ℝ}
    (Hp : GC.LongTime.AnalyticSurgeryProfile Fs δ) (Ctime : ℝ≥0) (hP2 : P2_O2 Hp Ctime)
    (hP5 : P5_O3 Hp) (accuracy : Tendsto δ atTop (𝓝 0))
    (sl : ℕ → RegularSlice Fs.observation)
    (x : ∀ i, ((sliceSlabR_O3 Fs (sl i)).restrictIncoming le_rfl (sliceSlabR_O3 Fs (sl i)).lt le_rfl).terminalRegularOpen)
    (hQ : ∀ i, 1 ≤ (sliceSlabR_O3 Fs (sl i)).flow.scalar (sl i).time (x i).val)
    (hqQ : ∀ i, (Hp.parameters.neckRadius (sl i).time ^ 2)⁻¹ ≤ (sliceSlabR_O3 Fs (sl i)).flow.scalar (sl i).time (x i).val)
    (hqlim : Tendsto (fun i => (Hp.parameters.neckRadius (sl i).time ^ 2)⁻¹ / (sliceSlabR_O3 Fs (sl i)).flow.scalar (sl i).time (x i).val) atTop (𝓝 0))
    {alpha : ℝ} (halpha : 0 < alpha) (halpha1 : alpha < 1 / 2000000)
    (heps : 13000 * (13000 * Hp.epsilon) ≤
      min (neckModelTolerance (alpha / 26000)) ((alpha / 26000) / 64))
    {rho : ℝ} (hrho : 0 < rho) (f : ℕ → ℕ) (hf : StrictMono f)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrlim : Tendsto r atTop (𝓝 rho))
    (Pl : PointedRiemannianManifold.{u, 0, 0} ThreeModel)
    (F : PointedRiemannianConvergenceMaps
      (regularSequence Fs sl x hQ) Pl f)
    (M : MetricConvergenceData F)
    (hcanonical : ∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    (hradial : ∀ z : Pl.M, riemannianEDistOf Pl.metric Pl.basepoint z < ENNReal.ofReal rho)
    (hcompact : ∀ R : ℝ, 0 ≤ R → R < rho →
      IsCompact (riemannianClosedBallOf Pl.metric Pl.basepoint R))
    (hcapture : ∀ n, riemannianClosedBallOf
      (scaleMetric ((sliceSlabR_O3 Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((sliceSlabR_O3 Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistoryR_O3 Fs (sl (f n))).stage (Fin.last (sliceHistoryR_O3 Fs (sl (f n))).eventCount))).metric)
      (x (f n)) (r n) ⊆ F.target n)
    (hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y ∈ F.source n, ∀ v : TangentSpace ThreeModel y,
      (1 - ε) * Pl.metric.inner y v v ≤
        (scaleMetric ((sliceSlabR_O3 Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val)
          (zero_lt_one.trans_le (hQ (f n)))
          ((sliceSlabR_O3 Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistoryR_O3 Fs (sl (f n))).stage (Fin.last (sliceHistoryR_O3 Fs (sl (f n))).eventCount))).metric).inner (F.map n y)
          (mfderiv ThreeModel ThreeModel (F.map n) y v)
          (mfderiv ThreeModel ThreeModel (F.map n) y v))
    (z : ∀ n, ((sliceSlabR_O3 Fs (sl (f n))).restrictIncoming le_rfl (sliceSlabR_O3 Fs (sl (f n))).lt le_rfl).terminalRegularOpen)
    (hfinite : ∀ n, riemannianEDistOf
      (scaleMetric ((sliceSlabR_O3 Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((sliceSlabR_O3 Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistoryR_O3 Fs (sl (f n))).stage (Fin.last (sliceHistoryR_O3 Fs (sl (f n))).eventCount))).metric)
      (x (f n)) (z n) ≠ ⊤)
    (hdist : Tendsto (fun n => (riemannianEDistOf
      (scaleMetric ((sliceSlabR_O3 Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((sliceSlabR_O3 Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistoryR_O3 Fs (sl (f n))).stage (Fin.last (sliceHistoryR_O3 Fs (sl (f n))).eventCount))).metric)
      (x (f n)) (z n)).toReal) atTop (𝓝 rho))
    (hhigh : Tendsto (fun n => metricScalarAt
      ((sliceSlabR_O3 Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistoryR_O3 Fs (sl (f n))).stage (Fin.last (sliceHistoryR_O3 Fs (sl (f n))).eventCount))).metric (z n) /
        (sliceSlabR_O3 Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val) atTop atTop)
    (hQlim : Tendsto (fun n => (sliceSlabR_O3 Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val) atTop atTop)
    (hlate : Tendsto (fun i => (sl i).time) atTop atTop) :
    ∃ γ : ℝ → Pl.M, γ 0 = Pl.basepoint ∧ UnitRay Pl.metric γ rho ∧
      ∃ W : TopologicalSpace.Opens Pl.M,
      ∃ E : MarkedEnd (regularSequence Fs sl x hQ) f Pl F W γ rho ((1-alpha)/alpha^2),
        PhysicalConclusion (regularPhysical Fs sl x hQ) (fun i => (sl i).time) E ∧
        let i := f ∘ E.rows
        let ℓ := fun n => (regularPhysical Fs sl x hQ).secondRadius (i n) (rho - E.times n)
        let positive := fun n => div_pos (sub_pos.mpr (E.times n).2.2)
          (Real.sqrt_pos.mpr ((regularPhysical Fs sl x hQ).positive (i n)))
        let g := fun n => (sliceSlabR_O3 Fs (sl (i n))).flow.base.metric (sl (i n)).time
        let Z := NeckTrace.endpointStages (fun n => (sl (i n)).stage) g
          (fun n => (E.originalMark n).val) ℓ positive
        NeckTrace.SecondLimit Z ((1/(4*Hp.C2))/(2*Real.sqrt (3*E.scalarLimit))) E.scalarLimit := by
  obtain ⟨γ,hzero,hray,W,E,_,_,κ,hκ,ι,hι,physical,product,_,volume,_,_,_,_,jets⟩ :=
    curvature_derivatives_from_regular_surgery_slices Hp Ctime hP2 hP5 accuracy sl x hQ hqQ hqlim
      halpha halpha1 heps hrho f hf r hr hrlim Pl F M hcanonical hradial hcompact hcapture
      hlower z hfinite hdist hhigh hQlim hlate
  refine ⟨γ,hzero,hray,W,E,physical,?_⟩
  let D := regularPhysical Fs sl x hQ
  let i := f ∘ E.rows
  let d := fun n => rho - E.times n
  let ℓ := fun n => D.secondRadius (i n) (d n)
  let b := (1/(4*Hp.C2))/(2*Real.sqrt (3*E.scalarLimit))
  have Ap := E.positive
  have root := Real.sqrt_pos.mpr Ap
  have cp := zero_lt_one.trans_le Hp.C2_ge_one
  have hℓ (n : ℕ) : 0 < ℓ n := physical.2.1 n
  have hsmall : Tendsto ℓ atTop (𝓝 0) := by
    have hd : Tendsto d atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := rho)).sub E.reaches
    apply squeeze_zero (fun n => (hℓ n).le) _ hd
    intro n
    have h1 : 1 ≤ Real.sqrt (D.Q (i n)) := (Real.one_le_sqrt).mpr (hQ (i n))
    exact div_le_self (sub_pos.mpr (E.times n).2.2).le h1
  have floor : b ≤ 1/(8*Real.sqrt E.scalarLimit) := by
    have root' : Real.sqrt E.scalarLimit ≤ Real.sqrt (3*E.scalarLimit) :=
      Real.sqrt_le_sqrt (by linarith)
    have mult := (le_mul_of_one_le_left (Real.sqrt_nonneg _) Hp.C2_ge_one :
      Real.sqrt (3*E.scalarLimit) ≤ Hp.C2 * Real.sqrt (3*E.scalarLimit))
    dsimp only [b]
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [root',mult])
  have radius := one_div_le_one_div_of_le (show 0 < 4*Real.sqrt E.scalarLimit by positivity)
    (show 4*Real.sqrt E.scalarLimit ≤ 8*Real.sqrt E.scalarLimit by linarith)
  obtain ⟨phi,adm,pin⟩ := slice_pinching_O3 Hp
  apply NeckTrace.second_limit_of_closed_stages _ _ _ ℓ hℓ hsmall
    (show 0 < b by dsimp [b]; positivity) hκ product _ phi adm _ jets
  · filter_upwards [volume] with n V
    apply volume_tests_mono V
    · simpa only [mul_one_div] using mul_le_mul_of_nonneg_left floor (hℓ n).le
    · simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (floor.trans radius) (hℓ n).le
  · intro n y
    let s := sl (i n)
    exact (pin s).2.1 s.time ⟨(sliceSlabR_O3 Fs s).lt.le,le_rfl⟩ y

end RicciFlow.Book.ConeMark
