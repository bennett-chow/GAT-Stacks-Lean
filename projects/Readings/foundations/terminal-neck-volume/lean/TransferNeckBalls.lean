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
