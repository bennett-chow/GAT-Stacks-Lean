/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.ScalarProductDistortion
import RicciFlow.CheegerNaber2015.AlmostSplitting.LocalProductUltralimit
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.Geodesic

/-! # A selected scalar coordinate on original finite splitting balls -/

noncomputable section

open Set Metric Manifold Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry

open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers

universe u
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- One original splitting ball with its native manifold, metric and selected
component. The dimension is fixed while the target rank may vary with the ball. -/
structure ScalarSplittingObservation (n : ℕ) (S δ : ℝ) where
  M : Type u
  [topology : TopologicalSpace M]
  [charts : ChartedSpace (Euc n) M]
  [smoothManifold : IsManifold (𝓡 n) ∞ M]
  [hausdorff : T2Space M]
  [tangentHausdorff : T2Space (TangentBundle (𝓡 n) M)]
  [sigmaCompact : SigmaCompactSpace M]
  [connected : ConnectedSpace M]
  metric : SmoothRiemannianMetric (𝓡 n) M
  complete : RiemannianMetricComplete metric
  center : M
  rank : ℕ
  tuple : Fin rank → M → ℝ
  component : Fin rank
  ricci : RicciBoundedBelow metric (-((n - 1 : ℕ) : ℝ) * δ)
  splitting : IsComponentSplittingOnBall metric tuple center S δ

namespace ScalarSplittingObservation

attribute [instance] topology charts smoothManifold hausdorff tangentHausdorff
  sigmaCompact connected

variable {n : ℕ} {S δ : ℝ} (b : ScalarSplittingObservation.{u} n S δ)

instance : PseudoMetricSpace b.M :=
  letI := Manifold.metrizableSpace (𝓡 n) b.M
  b.metric.toPseudoMetricSpace

/-- The literal splitting coordinate centered at the observed basepoint. -/
def centered (x : b.M) : ℝ := b.tuple b.component x - b.tuple b.component b.center

/-- A bounded continuation used only to evaluate the scalar on arbitrary
ultralimit representatives. It equals the centered coordinate inside the source ball. -/
def boundedCoordinate (x : b.M) : ℝ := max (-2 * S) (min (2 * S) (b.centered x))

theorem abs_boundedCoordinate (x : b.M) : |b.boundedCoordinate x| ≤ 2 * S := by
  have hS := b.splitting.radius_pos
  apply abs_le.mpr
  constructor
  · exact (by linarith : -(2 * S) ≤ -2 * S).trans (le_max_left ..)
  · exact max_le (by linarith) (min_le_left ..)

theorem mem_riemannianBall_iff {x y : b.M} {r : ℝ} :
    y ∈ riemannianBallOf b.metric x r ↔ dist y x < r := by
  change edist x y < ENNReal.ofReal r ↔ _
  rw [edist_lt_ofReal, dist_comm]

theorem mem_riemannianClosedBall_iff {x y : b.M} {r : ℝ} (hr : 0 ≤ r) :
    y ∈ riemannianClosedBallOf b.metric x r ↔ dist y x ≤ r := by
  change edist x y ≤ ENNReal.ofReal r ↔ _
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hr, dist_comm]

theorem boundedCoordinate_eq {x : b.M} (hn : 0 < n) (hδ : δ ≤ 1)
    (hx : x ∈ ball b.center S) : b.boundedCoordinate x = b.centered x := by
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  have h1 : 0 < 1 + δ := by linarith [b.splitting.tolerance_pos]
  have h := abs_sub_le_radial_dist_mul_of_gradient_bound b.metric b.complete b.center h1.le
    ((b.splitting.smooth b.component).of_le (by simp)) (b.splitting.gradient b.component)
    (b.mem_riemannianBall_iff.mpr hx)
  change |b.centered x| ≤ dist b.center x * (1 + δ) at h
  have he : |b.centered x| ≤ 2 * S := by
    have hs : dist b.center x < S := by rwa [dist_comm]
    nlinarith [mul_nonneg (dist_nonneg (x := b.center) (y := x)) (sub_nonneg.mpr hδ)]
  unfold boundedCoordinate
  rw [min_eq_right (abs_le.mp he).2, max_eq_right (by linarith [(abs_le.mp he).1])]

@[simp] theorem centered_center : b.centered b.center = 0 := sub_self _

theorem exists_segment (hn : 0 < n) (x y : b.M) :
    ∃ γ : Path x y, ∀ s t, dist (γ s) (γ t) = dist s t * dist x y := by
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  exact exists_constant_speed_path b.metric b.complete x y

end ScalarSplittingObservation
end DifferentialGeometry
