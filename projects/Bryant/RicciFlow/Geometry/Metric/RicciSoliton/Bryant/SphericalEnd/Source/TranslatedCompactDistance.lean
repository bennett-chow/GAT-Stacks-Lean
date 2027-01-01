/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Comparison.BallCapture
import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
import DifferentialGeometry.Geometry.Metric.Distance.MetricLocality

/-! # Uniform ambient distance comparisons for every pair in an inner marked ball -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Topology Manifold ContDiff ENNReal
namespace BryantBlueprint.SteadyTranslation

variable {E F H H' P M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] [T2Space P] [PreconnectedSpace P]
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M] [PreconnectedSpace M]


/-- A metric comparison on one buffered source ball controls ambient distances of
every pair in the inner ball, with the same constant. The lower estimate accounts
for competing paths in the entire target via compact-ball capture. -/
theorem ambient_distance_comparison_on_ball (g : SmoothRiemannianMetric I P)
    (G : SmoothRiemannianMetric J M) (φ : PartialDiffeomorph I J P M ∞)
    (o : P) {R L : ℝ} (hR : 0 ≤ R) (hL : 0 < L)
    (hc : ∀ x r, IsCompact (riemannianClosedBallOf g x r))
    (hs : riemannianClosedBallOf g o (3 * R + 1) ⊆ φ.source)
    (hq : ∀ x ∈ riemannianClosedBallOf g o (3 * R + 1), ∀ v : TangentSpace I x,
      let w := mfderiv I J (φ : P → M) x v
      g.inner x v v ≤ L^2 * G.inner (φ x) w w ∧ G.inner (φ x) w w ≤ L^2 * g.inner x v v)
    {x y : P} (hx : x ∈ riemannianClosedBallOf g o R) (hy : y ∈ riemannianClosedBallOf g o R) :
    let a := (riemannianEDistOf g x y).toReal
    let b := (riemannianEDistOf G (φ x) (φ y)).toReal
    a ≤ L*b ∧ b ≤ L*a := by
  intro a b
  have he : riemannianEDistOf g x y = ENNReal.ofReal a :=
    (ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g x y)).symm
  have he' : riemannianEDistOf G (φ x) (φ y) = ENNReal.ofReal b :=
    (ENNReal.ofReal_toReal (riemannianEDistOf_ne_top G (φ x) (φ y))).symm
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hnear : a ≤ 2*R := by
    have h := riemannianEDistOf_triangle g x o y
    rw [he,riemannianEDistOf_comm g x o] at h
    have h' := h.trans (add_le_add hx hy)
    rw [← ENNReal.ofReal_add hR hR] at h'
    linarith [(ENNReal.ofReal_le_ofReal_iff (add_nonneg hR hR)).mp h']
  have hsub {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 2*R+1) :
      riemannianClosedBallOf g x r ⊆ riemannianClosedBallOf g o (3 * R + 1) :=
    riemannianClosedBallOf_subset_of_add_radius_le g hR hr (by linarith) hx
  constructor
  · by_contra! hn
    obtain ⟨r, hsmall, hbig⟩ := exists_between hn
    have hr : 0 < r := (mul_nonneg hL.le hb).trans_lt hsmall
    have hs₁ := hsub hr.le (by linarith)
    have hcap :=
      DifferentialGeometry.PartialDiffeomorph.ball_subset_image_closedBall_of_metric_lower
      g G φ x hr hL (hc x r) (hs₁.trans hs) (fun z hz v => (hq z (hs₁ hz) v).1)
    have hy' : φ y ∈ riemannianBallOf G (φ x) (r/L) := by
      change riemannianEDistOf G (φ x) (φ y) < _
      rw [he',ENNReal.ofReal_lt_ofReal_iff (div_pos hr hL)]
      exact (lt_div_iff₀ hL).mpr (mul_comm L b ▸ hsmall)
    obtain ⟨z,hz,hzy⟩ := hcap hy'
    have hys : y ∈ φ.source := hs (hy.trans (ENNReal.ofReal_le_ofReal (by linarith)))
    have hyz := φ.injOn (hs (hs₁ hz)) hys hzy
    have ha' : a ≤ r :=
      (ENNReal.ofReal_le_ofReal_iff hr.le).mp (he ▸ (hyz ▸ hz : y ∈ riemannianClosedBallOf g x r))
    exact (not_lt.mpr ha') hbig
  · have hr : 0 < 2*R+1 := by linarith
    have hs₁ := hsub hr.le le_rfl
    have hy' : riemannianEDistOf g x y < ENNReal.ofReal (2*R+1) := by
      rw [he, ENNReal.ofReal_lt_ofReal_iff hr]
      linarith
    have hu := edistOf_map_le_of_metric_upper_on_ball g G φ x y hr hL (hs₁.trans hs)
      (fun z hz v => (hq z (hs₁ hz) v).2) hy'
    rw [he, he', ← ENNReal.ofReal_mul hL.le] at hu
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL.le ha)).mp hu

end BryantBlueprint.SteadyTranslation
