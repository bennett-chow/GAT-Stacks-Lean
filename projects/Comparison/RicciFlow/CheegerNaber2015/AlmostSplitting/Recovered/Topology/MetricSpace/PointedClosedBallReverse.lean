/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedInverse
import Mathlib.Tactic

/-! Reverse transfer of pointed convergence through actual based closed-ball approximations. -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Metric

/-- Based maps between expanding exact closed balls, with vanishing distortion
and coverage error, transfer pointed convergence in the reverse direction. -/
theorem tendstoPointedGromovHausdorff_of_closedBall_approximations_reverse
    (X Y : ℕ → Type*) [∀ i, PseudoMetricSpace (X i)] [∀ i, PseudoMetricSpace (Y i)]
    (o : ∀ i, X i) (p : ∀ i, Y i) {Z : Type*} [PseudoMetricSpace Z] (q : Z)
    (hlim : TendstoPointedGromovHausdorff X o q)
    (R δ : ℕ → ℝ) (hR : ∀ i, 0 ≤ R i)
    (hRtop : Tendsto R atTop atTop) (hδ : Tendsto δ atTop (𝓝 0))
    (F : ∀ i, closedBall (o i) (R i) → closedBall (p i) (R i))
    (hF0 : ∀ i, F i ⟨o i, mem_closedBall_self (hR i)⟩ =
      ⟨p i, mem_closedBall_self (hR i)⟩)
    (hFd : ∀ i x y, |dist (F i x) (F i y) - dist x y| ≤ δ i)
    (hFden : ∀ i y, ∃ x, dist (F i x) y ≤ δ i) :
    TendstoPointedGromovHausdorff Y p q := by
  intro r hr ε hε
  let η := min (r / 16) (ε / 32)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηr : η ≤ r / 16 := min_le_left _ _
  have hηε : η ≤ ε / 32 := min_le_right _ _
  filter_upwards [hRtop.eventually_gt_atTop (2 * (2 * r) + 1),
    hδ.eventually_lt_const (show 0 < η / 4 by positivity),
    hlim (2 * r) (by positivity) (4 * η) (by positivity)] with i hRi hδi hi
  obtain ⟨g, hg0, hgd, hgden⟩ := hi
  let inc : ball (o i) (2 * (2 * r)) → closedBall (o i) (R i) := fun x => ⟨x, by
    have hx : dist (x : X i) (o i) < 2 * (2 * r) := x.property
    change dist (x : X i) (o i) ≤ R i
    linarith⟩
  let f : ball (o i) (2 * (2 * r)) → Y i := fun x => F i (inc x)
  have hf0 : f ⟨o i, mem_ball_self (by positivity)⟩ = p i :=
    congrArg Subtype.val (hF0 i)
  have hfd (x y : ball (o i) (2 * (2 * r))) : |dist (f x) (f y) - dist x y| ≤ η :=
    (hFd i (inc x) (inc y)).trans (by linarith)
  have hfden : ∀ y, y ∈ ball (p i) (2 * (2 * r) - η) → ∃ x, dist (f x) y ≤ η := by
    intro y hy
    have hy' : dist y (p i) < 2 * (2 * r) - η := hy
    have hyR : y ∈ closedBall (p i) (R i) := by
      change dist y (p i) ≤ R i
      linarith
    obtain ⟨x, hx⟩ := hFden i ⟨y, hyR⟩
    have hd := (abs_le.mp (hFd i x ⟨o i, mem_closedBall_self (hR i)⟩)).1
    rw [hF0 i] at hd
    change -(δ i) ≤ dist (F i x : Y i) (p i) - dist (x : X i) (o i) at hd
    have ht := dist_triangle (F i x : Y i) y (p i)
    have hx' : dist (F i x : Y i) y ≤ δ i := hx
    have hxball : (x : X i) ∈ ball (o i) (2 * (2 * r)) := by
      change dist (x : X i) (o i) < 2 * (2 * r)
      linarith
    exact ⟨⟨x, hxball⟩, hx'.trans (by linarith)⟩
  obtain ⟨G, hG0, hGd, hGden⟩ := exists_pointed_approximation_inverse
    (o i) (p i) (2 * r) η (by positivity) hη (by linarith)
    f hf0 hfd hfden
  obtain ⟨H, hH0, hHd, hHden⟩ := exists_pointed_approximation_comp
    (p i) (o i) q r (4 * η) hr (by positivity) (by linarith)
    G g hG0 hg0 hGd hgd hGden hgden
  refine ⟨H, hH0, fun x y => (hHd x y).trans (by linarith), ?_⟩
  intro y hy
  obtain ⟨x, hx⟩ := hHden y (ball_subset_ball (by linarith) hy)
  exact ⟨x, hx.trans (by linarith)⟩
end Metric
