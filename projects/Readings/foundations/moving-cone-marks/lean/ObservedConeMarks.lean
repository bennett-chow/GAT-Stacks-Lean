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

/-- A finite escape limit of the actual regular observations produces one
increasing sequence of physical stages, a positive lower bound at the moving
mark in its distance units, and capture on the full closed stage. -/
theorem diagonal_from_regular_surgery_slices {P₀ : OrientedThreeStage.{u}} {g₀ : P₀.Metric}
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
        PhysicalConclusion (regularPhysical Fs sl x hQ) (fun i => (sl i).time) E ∧
        let i := f ∘ E.rows
        let d := fun n => rho - E.times n
        let ℓ := fun n => (regularPhysical Fs sl x hQ).secondRadius (i n) (d n)
        Tendsto (fun n => (sliceSlabR_O3 Fs (sl (i n))).flow.scalar (sl (i n)).time
          (E.originalMark n).val * (ℓ n)^2) atTop (𝓝 E.scalarLimit) ∧
        ∀ᶠ n in atTop, riemannianClosedBallOf
          ((sliceSlabR_O3 Fs (sl (i n))).flow.base.metric (sl (i n)).time)
          (E.originalMark n).val (ℓ n/128) ⊆
          (fun y : W => (markMap (regularSequence Fs sl x hQ) f Pl F W (E.rows n) y).val) ''
            (riemannianClosedBallOf (Pl.metric.restrictOpen W) (E.marks n) (d n/8) ∩
              {y : W | (y : Pl.M) ∈ F.source (E.rows n)}) := by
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
  have get := diagonal_from_punctured_end (regularSequence Fs sl x hQ) f Pl F M hcanonical W γ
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
  obtain ⟨E⟩ := get qW a ha hmissing hK hcover xW times rayId ht hqW hdistW hRW hlower'
    ⟨B,by simpa only [hdistW] using hB⟩
  have age : ∀ᶠ n in atTop, 1 ≤ (regularPhysical Fs sl x hQ).Q (f n) * (sl (f n)).time := by
    filter_upwards [(hlate.comp hf.tendsto_atTop).eventually (eventually_ge_atTop 1)] with n hn
    exact one_le_mul_of_one_le_of_one_le (hQ _) hn
  have hphy := physical_conclusion_of_marked_end (regularPhysical Fs sl x hQ) hf
    (fun i => (sl i).time) (fun i => (sl i).positive) E zero_lt_one age
  refine ⟨γ, hzero, hiso, W, E, hphy, ?_⟩
  dsimp only [PhysicalConclusion] at hphy
  refine ⟨hphy.2.2.1.congr (fun n => ?_), ?_⟩
  · exact congrArg₂ (· * ·)
      (actual_terminal_scalar (sliceSlabR_O3 Fs (sl (f (E.rows n)))) (E.originalMark n)) rfl
  · filter_upwards [hphy.2.2.2.2.2] with n hn
    exact entire_stage_ball_is_represented (sliceSlabR_O3 Fs (sl (f (E.rows n)))) _ _
      (E.originalMark n) _ hn

end RicciFlow.Book.ConeMark
