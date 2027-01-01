/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.ApproximationLipschitzExtension
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.ProperLipschitzCompactness
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedCoordinateConvergence
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedApproximation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Coordinate control through expanding actual approximation maps. -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Metric
/-- One approximation on an expanding ball at each index suffices for pointed convergence. -/
theorem coordinates_of_expanding_approximations_generic
    (X : ℕ → Type*) [∀ n, PseudoMetricSpace (X n)] (o : ∀ n, X n)
    {Y C : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace C] (p : Y)
    (R δ : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hRtop : Tendsto R atTop atTop) (hδ : Tendsto δ atTop (𝓝 0))
    (F : ∀ n, ball (o n) (R n) → Y)
    (hbase : ∀ n, F n ⟨o n, by simpa using hR n⟩ = p)
    (hdist : ∀ n x y, |dist (F n x) (F n y) - dist x y| ≤ δ n)
    (hdense : ∀ n y, y ∈ ball p (R n - δ n) → ∃ x, dist (F n x) y ≤ δ n)
    (u : ∀ n, X n → C) (v : Y → C)
    (hcoord : ∀ r ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ x : ball (o n) (R n), (x : X n) ∈ ball (o n) r → dist (u n x) (v (F n x)) ≤ ε) :
    TendstoPointedGromovHausdorffWithCoordinates X o p u v := by
  intro r hr ε hε
  filter_upwards [hRtop.eventually_gt_atTop (r + 1),
    hδ.eventually_lt_const (show 0 < ε / 4 by positivity),
    hδ.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num),
    hcoord r ε hε] with n hn hnε hnδ hnc
  let inc : ball (o n) r → ball (o n) (R n) :=
    Set.inclusion (ball_subset_ball (by linarith))
  refine ⟨fun x => F n (inc x), hbase n, ?_, ?_, ?_⟩
  · intro x y
    have hh := hdist n (inc x) (inc y)
    change |dist (F n (inc x)) (F n (inc y)) - dist x y| ≤ δ n at hh
    exact hh.trans (by linarith)
  · intro y hy
    have hy' : dist y p < r - ε := hy
    have hyR : y ∈ ball p (R n - δ n) := by change dist y p < _; linarith
    obtain ⟨x, hx⟩ := hdense n y hyR
    have hd := (abs_le.mp (hdist n x ⟨o n, by simpa using hR n⟩)).1
    rw [hbase n] at hd
    change -(δ n) ≤ dist (F n x) p - dist (x : X n) (o n) at hd
    have ht := dist_triangle (F n x) y p
    have hxr : (x : X n) ∈ ball (o n) r := by change dist (x : X n) (o n) < r; linarith
    exact ⟨⟨x, hxr⟩, hx.trans (by linarith)⟩
  · intro x
    exact hnc (inc x) x.property
end Metric


