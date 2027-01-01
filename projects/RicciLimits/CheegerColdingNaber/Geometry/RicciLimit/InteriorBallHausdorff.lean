/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.HausdorffRadialBall
import CheegerColdingNaber.Geometry.Metric.Geodesic
import CheegerColdingNaber.Topology.MetricSpace.RadialGeodesic
import DifferentialGeometry.Geometry.Metric.Distance.MetricLocality

/-! Exact interior balls in an original Riemannian Hausdorff realization. -/
noncomputable section
open Bundle Manifold Set Filter Metric TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology
namespace DifferentialGeometry
variable {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Original inner-ball embeddings converge at their exact radius. The center
may move, with the stated geometric margin inside the original source ball. -/
theorem tendsto_hausdorff_riemannian_inner_closedBall
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {a s R : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hmargin : a + s ≤ R)
    {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) R → Z)
    (he : ∀ i x y, edist (e i x) (e i y) =
      riemannianEDistOf (g i) (x : M i) (y : M i))
    (x : ∀ i, riemannianClosedBallOf (g i) (o i) R)
    (hxa : ∀ i, (x i : M i) ∈ riemannianClosedBallOf (g i) (o i) a)
    (L : NonemptyCompacts Z)
    (hL : Tendsto (fun i => hausdorffDist (range (e i)) (L : Set Z)) atTop (𝓝 0))
    (z : Z) (hx : Tendsto (fun i => e i (x i)) atTop (𝓝 z)) :
    let hsub (i : ℕ) := riemannianClosedBallOf_subset_of_add_radius_le (g i)
      ha hs hmargin (hxa i)
    Tendsto (fun i => hausdorffDist (range (e i ∘ Set.inclusion (hsub i)))
      ((L : Set Z) ∩ closedBall z s)) atTop (𝓝 0) := by
  let : ∀ i, MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let X (i : ℕ) : Type _ := riemannianClosedBallOf (g i) (o i) R
  let : ∀ i, CompactSpace (X i) := fun i =>
    isCompact_iff_compactSpace.mp ((hg i).closedEBall_isCompact (o i) R)
  have hed (i : ℕ) (p q : M i) : edist p q = riemannianEDistOf (g i) p q := rfl
  have hei (i : ℕ) : Isometry (e i) := fun p q => (he i p q).trans (hed i p q).symm
  let hsub (i : ℕ) := riemannianClosedBallOf_subset_of_add_radius_le (g i)
    ha hs hmargin (hxa i)
  have hrad (i : ℕ) (y : X i) : ∃ w : X i,
      dist w (x i) ≤ s ∧ dist w y ≤ max (dist y (x i) - s) 0 := by
    obtain ⟨γ, hγ⟩ := Geometry.Riemannian.exists_constant_speed_path (g i) (hg i)
      (x i : M i) (y : M i)
    obtain ⟨w, hwd, hwy⟩ := exists_radial_point_of_geodesic
      (x i : M i) (y : M i) γ hγ s hs
    have hw : w ∈ riemannianClosedBallOf (g i) (x i : M i) s := by
      change riemannianEDistOf (g i) (x i : M i) w ≤ ENNReal.ofReal s
      rw [← hed, edist_dist, dist_comm, hwd]
      exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
    refine ⟨⟨w, hsub i hw⟩, ?_, ?_⟩
    · change dist w (x i : M i) ≤ s
      rw [hwd]
      exact min_le_left _ _
    · exact hwy.le
  have hconv := tendsto_hausdorff_closedBall_image_of_radial_truncation
    X e hei x L hL z hx hs hrad
  have hset (i : ℕ) : range (e i ∘ Set.inclusion (hsub i)) =
      e i '' closedBall (x i) s := by
    ext v
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨Set.inclusion (hsub i) y, ?_, rfl⟩
      change dist (y : M i) (x i : M i) ≤ s
      have hh := y.property
      change riemannianEDistOf (g i) (x i : M i) (y : M i) ≤ ENNReal.ofReal s at hh
      rw [← hed, edist_dist, dist_comm] at hh
      exact (ENNReal.ofReal_le_ofReal_iff hs).mp hh
    · rintro ⟨y, hy, rfl⟩
      have hys : (y : M i) ∈ riemannianClosedBallOf (g i) (x i : M i) s := by
        change riemannianEDistOf (g i) (x i : M i) (y : M i) ≤ ENNReal.ofReal s
        rw [← hed, edist_dist, dist_comm]
        exact ENNReal.ofReal_le_ofReal hy
      exact ⟨⟨y, hys⟩, rfl⟩
  simpa only [hset] using hconv
end DifferentialGeometry
