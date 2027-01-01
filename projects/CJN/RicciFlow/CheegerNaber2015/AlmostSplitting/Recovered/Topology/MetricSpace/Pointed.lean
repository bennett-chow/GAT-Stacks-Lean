/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! Pointed convergence through open source balls and an explicit inner target buffer.
This follows BBI Definition 8.1.1, p.272; non-strict errors use the equivalent epsilon-slack
convention. No length-space or exact closed-ball convergence is assumed. -/

noncomputable section
open Set Filter Metric
open scoped Topology
namespace Metric

/-- Pointed Gromov–Hausdorff convergence expressed by bounded-radius approximations.
The maps preserve the basepoint; their images capture the smaller target ball with
an explicit radius buffer. Properness, when needed, is a separate hypothesis. -/
def TendstoPointedGromovHausdorff
    (X : ℕ → Type*) [∀ n, PseudoMetricSpace (X n)] (o : ∀ n, X n)
    {Y : Type*} [PseudoMetricSpace Y] (p : Y) : Prop :=
  ∀ R : ℝ, ∀ hR : 0 < R, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∃ f : ball (o n) R → Y,
      f ⟨o n, by simp only [mem_ball, dist_self]; exact hR⟩ = p ∧
      (∀ x y, |dist (f x) (f y) - dist x y| ≤ ε) ∧
      ∀ y, y ∈ ball p (R - ε) → ∃ x, dist (f x) y ≤ ε

/-- A cofinal compact-ball approximation family gives pointed convergence on
all positive radii, including radii not belonging to the chosen exhaustion. -/
theorem tendstoPointedGromovHausdorff_of_exhausting_approximations
    (X : ℕ → Type*) [∀ n, PseudoMetricSpace (X n)] (o : ∀ n, X n)
    {Y : Type*} [PseudoMetricSpace Y] (p : Y)
    (R : ℕ → ℝ) (hR : ∀ m, 0 ≤ R m) (hRtop : Tendsto R atTop atTop)
    (F : ∀ m n, closedBall (o n) (R m) → Y)
    (hp : ∀ m n, F m n ⟨o n, by simp only [mem_closedBall, dist_self]; exact hR m⟩ = p)
    (δ : ℕ → ℕ → ℝ) (hδ : ∀ m, Tendsto (δ m) atTop (𝓝 0))
    (hdist : ∀ m n x y, |dist (F m n x) (F m n y) - dist x y| ≤ 2 * δ m n)
    (hdense : ∀ m n y, y ∈ ball p (R m) → ∃ x, dist (F m n x) y ≤ 2 * δ m n) :
    TendstoPointedGromovHausdorff X o p := by
  intro r hr ε hε
  obtain ⟨m, hm⟩ := (hRtop.eventually_gt_atTop r).exists
  filter_upwards [(hδ m).eventually_lt_const (show 0 < ε / 4 by positivity)] with n hn
  let inc : ball (o n) r → closedBall (o n) (R m) :=
    Set.inclusion (fun _ hx => hx.le.trans hm.le)
  let f := F m n ∘ inc
  refine ⟨f, ?_, ?_, ?_⟩
  · exact hp m n
  · intro x y
    have hh := hdist m n (inc x) (inc y)
    change |dist (f x) (f y) - dist x y| ≤ 2 * δ m n at hh
    exact hh.trans (by linarith)
  · intro y hy
    have hy' : dist y p < r - ε := hy
    have hym : y ∈ ball p (R m) := by change dist y p < R m; linarith
    obtain ⟨x, hx⟩ := hdense m n y hym
    have hd := (abs_le.mp (hdist m n x
      ⟨o n, by simp only [mem_closedBall, dist_self]; exact hR m⟩)).1
    rw [hp m n] at hd
    have htri := dist_triangle (F m n x) y p
    have hxr : (x : X n) ∈ ball (o n) r := by
      change dist (x : X n) (o n) < r
      change -(2 * δ m n) ≤ dist (F m n x) p - dist (x : X n) (o n) at hd
      linarith
    refine ⟨⟨x, hxr⟩, ?_⟩
    change dist (F m n x) y ≤ ε
    exact hx.trans (by linarith)
end Metric
