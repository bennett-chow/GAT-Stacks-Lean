import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Scaling
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.Background
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.IncompleteLocal
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PointedPinchingLimit
import DifferentialGeometry.Geometry.Curvature.OperatorScaling
import DifferentialGeometry.Geometry.Neck.BallVolume
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckRegionBoundary
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.VolumeTransport
import DifferentialGeometry.Geometry.Measure.BallComparison
import DifferentialGeometry.Geometry.Metric.Distance.MetricLocality
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.AmbientQuadraticControl
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.ScalarRescaling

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
