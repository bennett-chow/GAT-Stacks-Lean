/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Metric.RestrictionDistance

/-!
# Centered distances and balls inside an open source

An ambient ball contained in an open source has the same centered distance
as the restricted metric. This follows from the existing short-path bound,
without completeness, connectedness or an injectivity hypothesis.
-/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.Geometry.Metric
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Centered intrinsic and ambient distances agree throughout any ambient
ball contained in the open source. -/
theorem riemannianEDistOf_restrictOpen_eq_of_mem_ball
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) [T2Space U]
    (p q : U) {R : ℝ} (hball : riemannianBallOf g p.val R ⊆ U)
    (hq : (q : M) ∈ riemannianBallOf g p.val R) :
    riemannianEDistOf (g.restrictOpen U) p q = riemannianEDistOf g p.val q.val := by
  apply le_antisymm
  · by_contra hnot
    have hd := lt_of_not_ge hnot
    obtain ⟨r, hr, hrmin⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_min hd hq)
    have hsmall : riemannianBallOf g p.val (r : ℝ) ⊆ U := by
      intro x hx
      apply hball
      have hrR : (r : ℝ≥0∞) < ENNReal.ofReal R := hrmin.trans_le (min_le_right _ _)
      have hx' : riemannianEDistOf g p.val x < (r : ℝ≥0∞) := by
        change riemannianEDistOf g p.val x < ENNReal.ofReal (r : ℝ) at hx
        simpa only [ENNReal.ofReal_coe_nnreal] using hx
      exact hx'.trans hrR
    have hi := riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset
      g U p q hsmall (by simpa only [ENNReal.ofReal_coe_nnreal] using hr)
    have hi' : riemannianEDistOf (g.restrictOpen U) p q < (r : ℝ≥0∞) := by
      simpa only [ENNReal.ofReal_coe_nnreal] using hi
    exact (lt_asymm hi' (hrmin.trans_le (min_le_left _ _)))
  · exact riemannianEDistOf_le_restrictOpen g U p q

/-- Every ambient ball contained in an open source equals the preimage ball
for its restricted metric, at the same center and radius. -/
theorem riemannianBallOf_restrictOpen_eq_preimage_of_subset
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) [T2Space U]
    (p : U) {r : ℝ} (hball : riemannianBallOf g p.val r ⊆ U) :
    riemannianBallOf (g.restrictOpen U) p r =
      (Subtype.val : U → M) ⁻¹' riemannianBallOf g p.val r := by
  ext q
  constructor
  · intro hq
    exact (riemannianEDistOf_le_restrictOpen g U p q).trans_lt hq
  · intro hq
    change riemannianEDistOf (g.restrictOpen U) p q < ENNReal.ofReal r
    rw [riemannianEDistOf_restrictOpen_eq_of_mem_ball g U p q hball hq]
    exact hq

/-- A closed ball strictly inside a contained ambient ball is also exactly
preserved by restriction to the open source. -/
theorem riemannianClosedBallOf_restrictOpen_eq_preimage_of_ball_subset
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) [T2Space U]
    (p : U) {r R : ℝ} (hR : 0 < R) (hrR : r < R)
    (hball : riemannianBallOf g p.val R ⊆ U) :
    riemannianClosedBallOf (g.restrictOpen U) p r =
      (Subtype.val : U → M) ⁻¹' riemannianClosedBallOf g p.val r := by
  ext q
  constructor
  · intro hq
    exact (riemannianEDistOf_le_restrictOpen g U p q).trans hq
  · intro hq
    have hqR : (q : M) ∈ riemannianBallOf g p.val R :=
      hq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hrR)
    change riemannianEDistOf (g.restrictOpen U) p q ≤ ENNReal.ofReal r
    rw [riemannianEDistOf_restrictOpen_eq_of_mem_ball g U p q hball hqR]
    exact hq

end DifferentialGeometry.Geometry.Metric
end
