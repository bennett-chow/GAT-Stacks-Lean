/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.PointedCoordinateConvergence

/-! The original coordinate convergence on each exhaustion map is pointed convergence. -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Metric

/-- Metric distortion, density and coordinate control along the same closed-ball
exhaustion give pointed coordinate convergence by restricting those maps. -/
theorem tendstoPointedGromovHausdorffWithCoordinates_of_exhaustion
    (X : ℕ → Type*) [∀ i, PseudoMetricSpace (X i)] (o : ∀ i, X i)
    {Z C : Type*} [PseudoMetricSpace Z] [PseudoMetricSpace C] (p : Z)
    (R : ℕ → ℝ) (hR : ∀ m, 0 ≤ R m) (hRtop : Tendsto R atTop atTop)
    (F : ∀ m i, closedBall (o i) (R m) → Z)
    (hbase : ∀ m i, F m i ⟨o i, mem_closedBall_self (hR m)⟩ = p)
    (δ : ℕ → ℕ → ℝ) (hδ : ∀ m, Tendsto (δ m) atTop (𝓝 0))
    (hdis : ∀ m i x y, |dist (F m i x) (F m i y) - dist x y| ≤ δ m i)
    (hdense : ∀ m i z, z ∈ ball p (R m) → ∃ x, dist (F m i x) z ≤ δ m i)
    (u : ∀ i, X i → C) (v : Z → C)
    (hcoord : ∀ m, ∀ a : ℝ, 0 < a → ∀ᶠ i in atTop,
      ∀ x : closedBall (o i) (R m), dist (u i x) (v (F m i x)) ≤ a) :
    TendstoPointedGromovHausdorffWithCoordinates X o p u v := by
  intro r hr a ha
  obtain ⟨m, hm⟩ := (hRtop.eventually_gt_atTop r).exists
  filter_upwards [(hδ m).eventually_lt_const (show 0 < a / 4 by positivity),
    hcoord m a ha] with i hi hic
  let inc : ball (o i) r → closedBall (o i) (R m) :=
    Set.inclusion (fun _ hx => (show dist _ (o i) < r from hx).le.trans hm.le)
  refine ⟨fun x => F m i (inc x), hbase m i, ?_, ?_, ?_⟩
  · intro x y
    have hh := hdis m i (inc x) (inc y)
    change |dist (F m i (inc x)) (F m i (inc y)) - dist x y| ≤ δ m i at hh
    exact hh.trans (by linarith)
  · intro y hy
    have hy' : dist y p < r - a := hy
    have hyR : y ∈ ball p (R m) := by change dist y p < R m; linarith
    obtain ⟨x, hx⟩ := hdense m i y hyR
    have hd := (abs_le.mp (hdis m i x ⟨o i, mem_closedBall_self (hR m)⟩)).1
    rw [hbase] at hd
    change -(δ m i) ≤ dist (F m i x) p - dist (x : X i) (o i) at hd
    have ht := dist_triangle (F m i x) y p
    have hxr : (x : X i) ∈ ball (o i) r := by
      change dist (x : X i) (o i) < r
      linarith
    exact ⟨⟨x, hxr⟩, hx.trans (by linarith)⟩
  · intro x
    exact hic (inc x)
end Metric
