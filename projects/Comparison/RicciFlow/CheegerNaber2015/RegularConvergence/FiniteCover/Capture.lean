import RicciFlow.CheegerNaber2015.RegularConvergence.FiniteCover.Alignment

/-! Coverage by inner chart disks, for the same comparison maps and their limit charts. -/
noncomputable section
open Manifold Metric Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u
variable {n : ℕ} {M : ℕ → Type u}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
  {Y : Type*} [MetricSpace Y] {U : TopologicalSpace.Opens Y}
  [ChartedSpace (Euc n) U] [IsManifold (𝓡 n) ∞ U]

/-- On any fixed observation ball, points mapping within r/4096 of the marked limit
point lie inside the source chart's r/1024 disk, uniformly for all sufficiently late indices. -/
theorem eventually_source_mem_chart_of_image_near
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (p c : ∀ i, M i)
    {r : ℝ} (hr : 0 < r) (φ : ∀ i, OpenPartialHomeomorph (Euc n) (M i))
    (h : ∀ i, IsEllipticChart (g i) (1 / 2) 2 (c i) r (φ i)) (b y : Y) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    ∀ C : ExpandingPointedComparisons p b,
      (∀ᶠ i in atTop, dist (c i) (p i) ≤ dist y b + 2) →
      (∀ᶠ i in atTop, dist (C.map i (c i)) y ≤ C.error i) →
      ∀ D : ℝ, ∀ᶠ i in atTop, ∀ z ∈ ball (p i) D, C.map i z ∈ ball y (r / 4096) →
        z ∈ φ i '' ball 0 (r / 1024) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro C hc he D
  filter_upwards [hc, he, C.radius_top.eventually_gt_atTop (max D (dist y b + 2)),
    C.error_zero.eventually_lt_const (show 0 < r / 16384 by positivity)] with i hi hε hR hE z hz hy
  have hcz : c i ∈ ball (p i) (C.radius i) :=
    hi.trans_lt ((le_max_right ..).trans_lt hR)
  have hobs : z ∈ ball (p i) (C.radius i) :=
    ball_subset_ball ((le_max_left ..).trans hR.le) hz
  have hd := (abs_le.mp (C.distortion i z hobs (c i) hcz)).1
  have htri := dist_triangle (C.map i z) y (C.map i (c i))
  rw [dist_comm y (C.map i (c i))] at htri
  have hy' : dist (C.map i z) y < r / 4096 := hy
  have hnear : riemannianEDistOf (g i) (φ i 0) z < ENNReal.ofReal ((r / 1024) * (1 / 2)) := by
    rw [(h i).chart.center]
    apply (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top _ _ _)).mpr
    change dist (c i) z < _
    rw [dist_comm]
    linarith
  exact ((h i).chart.mem_image_and_edist_symm_of_edist_lt (h i).ellipticity 0
    (by positivity) (by simp; linarith) hnear).1

/-- The fixed target ball about the original marked point lies in the image of the
limiting chart on a compact disk strictly inside the support disk. -/
theorem IsAlignedMovingChart.ball_subset_image
    (q : SmoothRiemannianMetric (𝓡 n) U) (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (p c : ∀ i, M i) {r : ℝ} (hr : 0 < r) (φ : ∀ i, OpenPartialHomeomorph (Euc n) (M i))
    (h : ∀ i, IsEllipticChart (g i) (1 / 2) 2 (c i) r (φ i)) (b y : Y)
    (e : OpenPartialHomeomorph (Euc n) U) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    ∀ C : ExpandingPointedComparisons p b,
      (∀ᶠ i in atTop, dist (c i) (p i) ≤ dist y b + 2) →
      (∀ᶠ i in atTop, dist (C.map i (c i)) y ≤ C.error i) →
      IsAlignedMovingChart q g φ C.map r e →
      ball y (r / 8192) ⊆ (fun z => (e z : Y)) '' closedBall (0 : Euc n) (r / 1024) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro C hc he A z hz
  let V := closedBall (0 : Euc n) (r / 1024)
  let f (a : Euc n) := (e a : Y)
  have hf : ContinuousOn f V := continuous_subtype_val.comp_continuousOn
    (e.continuousOn.mono (by rw [A.source_eq]; exact closedBall_subset_ball (by linarith)))
  have hcl := ((isCompact_closedBall (0 : Euc n) (r / 1024)).image_of_continuousOn hf).isClosed
  change z ∈ f '' V
  rw [← hcl.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨a, hab, hae, _⟩ := C.exists_recentered_lifts z
  let D := dist z b + 3
  have hcap := eventually_source_mem_chart_of_image_near g p c hr φ h b y C hc he D
  obtain ⟨i, hb, hd, hm, hA, hδ⟩ := (hab.and (hae.and (hcap.and ((A.uniform (ε / 2)
    (half_pos hε)).and (C.error_zero.eventually_lt_const (lt_min (half_pos hε)
      (show 0 < r / 8192 by positivity))))))).exists
  have hz' : dist z y < r / 8192 := hz
  obtain ⟨w, hw, hwa⟩ := hm (a i) (by change dist (a i) (p i) < D; dsimp [D]; linarith)
    (by change dist (C.map i (a i)) y < _; linarith [dist_triangle (C.map i (a i)) z y,
      (lt_min_iff.mp hδ).2])
  have hal := hA w (ball_subset_closedBall (ball_subset_ball (by linarith : r / 1024 ≤ r / 128) hw))
  rw [hwa] at hal
  refine ⟨f w, mem_image_of_mem f (ball_subset_closedBall hw), ?_⟩
  have hbnd := dist_triangle (e w : Y) (C.map i (a i)) z
  change dist z (e w : Y) < ε
  rw [dist_comm]
  linarith [(lt_min_iff.mp hδ).1]

end DifferentialGeometry.HarmonicRadius
