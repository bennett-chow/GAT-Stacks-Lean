/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.EuclideanCover.Comparisons

/-! Marked finite target nets and genuine moving harmonic chart centers. -/
noncomputable section
open Manifold Metric Filter Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Curvature Tensor0SBundle
universe u
variable {n : ℕ} {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Coordinates n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
local notation "E" => Coordinates n

theorem exists_twoBall_net {r : ℝ} (hr : 0 < r) :
    ∃ J : Finset E, 0 ∈ J ∧ (∀ j ∈ J, j ∈ closedBall 0 (4 / 3 : ℝ)) ∧
      ∀ y ∈ closedBall (0 : E) (4 / 3 : ℝ), ∃ j ∈ J, dist y j < r / 8192 := by
  classical
  obtain ⟨S, hS, hfin, hcov⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : E) (4 / 3 : ℝ)) (show 0 < r / 8192 by positivity)
  refine ⟨insert 0 hfin.toFinset, Finset.mem_insert_self .., ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact mem_closedBall_self (by norm_num)
    · exact hS (hfin.mem_toFinset.mp hj)
  · intro y hy
    obtain ⟨j, hj, hjy⟩ := mem_iUnion₂.mp (hcov hy)
    exact ⟨j, Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hj), hjy⟩

variable [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]

theorem TwoBallComparisons.exists_marked_centers
    {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {p : ∀ i, M i} (W : TwoBallComparisons g p)
    (hs : ∀ i, W.error i < 1 / 30) {J : Finset E} (hJ : ∀ j ∈ J, j ∈ closedBall 0 (4 / 3 : ℝ)) :
    ∃ c : J → ∀ i, M i, (∀ j i, (riemannianEDistOf (g i) (c j i) (p i)).toReal ≤ 3 / 2) ∧
      (∀ j i, dist (W.map i (c j i)) j.val ≤ 2 * W.error i) ∧
      ∀ j : J, j.val = 0 → ∀ i, c j i = p i := by
  classical
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  have H (j : J) (i : ℕ) : ∃ x : M i, dist x (p i) ≤ 3 / 2 ∧
      dist (W.map i x) j.val ≤ 2 * W.error i ∧ (j.val = 0 → x = p i) := by
    by_cases hj : j.val = 0
    · refine ⟨p i, by simp; norm_num, ?_, fun _ => rfl⟩
      simpa [hj] using W.center i
    have hjK := hJ j.val j.property
    obtain ⟨x, hx, ha⟩ := W.dense i j.val (closedBall_subset_closedBall (by norm_num) hjK)
    have hp : (riemannianEDistOf (g i) (p i) (p i)).toReal ≤ 2 := by
      change dist (p i) (p i) ≤ 2; simp
    have hd := (abs_le.mp (W.distortion i _ hx _ hp)).1
    have htri := dist_triangle (W.map i x) j.val (W.map i (p i))
    have htri' := dist_triangle j.val 0 (W.map i (p i))
    rw [dist_zero_left, dist_zero_right] at htri'
    refine ⟨x, ?_, by linarith [W.error_pos i], fun hh => (hj hh).elim⟩
    change -W.error i ≤ dist (W.map i x) (W.map i (p i)) - dist x (p i) at hd
    linarith [mem_closedBall_zero_iff.mp hjK, W.center i, hs i]
  choose c hc he h0 using H
  exact ⟨c, hc, he, fun j hj i => h0 j i hj⟩

end DifferentialGeometry.HarmonicRadius
