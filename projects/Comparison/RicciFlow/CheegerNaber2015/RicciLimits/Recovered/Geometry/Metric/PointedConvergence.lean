/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.Pointed
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! Bounded-radius Riemannian approximations give pointed convergence for the actual metric. -/

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry
open _root_.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

theorem tendstoPointedGromovHausdorff_of_riemannian_exhaustion
    (M : ℕ → Type*) [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
    [∀ n, IsManifold I ∞ (M n)] [∀ n, RegularSpace (M n)] [∀ n, PreconnectedSpace (M n)]
    (g : ∀ n, SmoothRiemannianMetric I (M n)) (o : ∀ n, M n)
    {Y : Type*} [PseudoMetricSpace Y] (b : Y)
    (R : ℕ → ℝ) (hR : ∀ m, 0 ≤ R m) (hRtop : Tendsto R atTop atTop)
    (F : ∀ m n, riemannianClosedBallOf (g n) (o n) (R m) → Y)
    (hbase : ∀ m n, F m n ⟨o n, by
      change riemannianEDistOf (g n) (o n) (o n) ≤ ENNReal.ofReal (R m)
      rw [riemannianEDistOf_self]; exact bot_le⟩ = b)
    (δ : ℕ → ℕ → ℝ) (hδ : ∀ m, Tendsto (δ m) atTop (𝓝 0))
    (hdist : ∀ m n x y, |dist (F m n x) (F m n y) -
      (riemannianEDistOf (g n) (x : M n) (y : M n)).toReal| ≤ 2 * δ m n)
    (hdense : ∀ m n y, y ∈ ball b (R m) → ∃ x, dist (F m n x) y ≤ 2 * δ m n) :
    let : ∀ n, PseudoMetricSpace (M n) := fun n => SmoothRiemannianMetric.toPseudoMetricSpace (g n)
    Metric.TendstoPointedGromovHausdorff M o b := by
  let : ∀ n, PseudoMetricSpace (M n) := fun n => SmoothRiemannianMetric.toPseudoMetricSpace (g n)
  have hball (m n : ℕ) : riemannianClosedBallOf (g n) (o n) (R m) =
      closedBall (o n) (R m) := by
    ext x
    change riemannianEDistOf (g n) (o n) x ≤ ENNReal.ofReal (R m) ↔ dist x (o n) ≤ R m
    rw [← SmoothRiemannianMetric.toPseudoMetricSpace_edist (g n), edist_dist,
      ENNReal.ofReal_le_ofReal_iff (hR m), dist_comm]
  let G (m n : ℕ) : closedBall (o n) (R m) → Y := fun x =>
    F m n ⟨x, (hball m n).symm ▸ x.property⟩
  apply Metric.tendstoPointedGromovHausdorff_of_exhausting_approximations M o b R hR hRtop
    G (fun m n => hbase m n) δ hδ
  · intro m n x y
    have hh := hdist m n ⟨x, (hball m n).symm ▸ x.property⟩
      ⟨y, (hball m n).symm ▸ y.property⟩
    change |dist (G m n x) (G m n y) - dist x y| ≤ 2 * δ m n at hh
    exact hh
  · intro m n y hy
    obtain ⟨x, hx⟩ := hdense m n y hy
    exact ⟨⟨x, hball m n ▸ x.property⟩, hx⟩
end DifferentialGeometry
