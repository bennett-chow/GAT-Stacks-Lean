/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.LinkApproximation
import RicciFlow.CheegerNaber2015.AlmostSplitting.GromovHausdorffSplitting

/-! Closed split-cone balls are Lipschitz functions of the link in compact GH distance. -/

noncomputable section

open Set WithLp GromovHausdorff
open scoped NNReal

namespace Metric.SplitCone

variable {k : ℕ} {Z W A : Type*} [MetricSpace Z] [MetricSpace W] [MetricSpace A]

theorem isometry_mapLink {f : Z → W} (hf : Isometry f) :
    Isometry (mapLink (k := k) f) := by
  apply Isometry.of_dist_eq
  intro x y
  have h := abs_dist_mapLink_sub_le f le_rfl (δ := 0)
    (fun z w => by simp [hf.dist_eq]) x y
  simpa only [mul_zero, abs_nonpos_iff, sub_eq_zero] using h

private theorem match_mapped_point (a : Z → A) (b : W → A) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ z, ∃ w, dist (a z) (b w) ≤ δ) (x : SplitCone k Z) :
    ∃ y : SplitCone k W, dist y vertex = dist x vertex ∧
      dist (mapLink a x) (mapLink b y) ≤ dist x vertex * δ := by
  have hu : ∃ v : EuclideanCone W, v.radius = x.snd.radius ∧
      dist (EuclideanCone.mapLink a x.snd) (EuclideanCone.mapLink b v) ≤ x.snd.radius * δ := by
    cases x.snd with
    | vertex => exact ⟨.vertex, rfl, by simp [EuclideanCone.mapLink, EuclideanCone.radius]⟩
    | ray r z =>
      obtain ⟨w, hw⟩ := h z
      refine ⟨.ray r w, rfl, ?_⟩
      change coneDistance (r.val, a z) (r.val, b w) ≤ r.val * δ
      have he := coneDistance_le_abs_sub_add_mul_dist (x := (r.val, a z)) (y := (r.val, b w))
        ⟨r.property.le, le_rfl⟩ ⟨r.property.le, le_rfl⟩
      change coneDistance _ _ ≤ |r.val - r.val| + r.val * dist (a z) (b w) at he
      rw [sub_self, abs_zero, zero_add] at he
      exact he.trans (mul_le_mul_of_nonneg_left hw r.property.le)
  obtain ⟨v, hv, hd⟩ := hu
  let y : SplitCone k W := toLp 2 (x.fst, v)
  refine ⟨y, (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by simp [dist_vertex_sq, y, hv]), ?_⟩
  have he : dist (mapLink a x) (mapLink b y) =
      dist (EuclideanCone.mapLink a x.snd) (EuclideanCone.mapLink b v) :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by simp [prod_dist_sq_eq_of_L2, mapLink, y])
  rw [he]
  refine hd.trans (mul_le_mul_of_nonneg_right ?_ hδ)
  exact (sq_le_sq₀ (EuclideanCone.radius_nonneg _) dist_nonneg).mp (by
    rw [dist_vertex_sq]; linarith [sq_nonneg ‖x.fst‖])

private theorem link_matching [Nonempty Z] [Nonempty W] [CompactSpace Z] [CompactSpace W]
    {a : Z → A} {b : W → A} (ha : Isometry a) (hb : Isometry b) (z : Z) :
    ∃ w, dist (a z) (b w) ≤ hausdorffDist (range a) (range b) := by
  have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded (range_nonempty a) (range_nonempty b)
    (isCompact_range ha.continuous).isBounded (isCompact_range hb.continuous).isBounded
  obtain ⟨_, ⟨w, rfl⟩, he⟩ := (isCompact_range hb.continuous).exists_infDist_eq_dist
    (range_nonempty b) (a z)
  exact ⟨w, he ▸ infDist_le_hausdorffDist_of_mem (mem_range_self z) hf⟩

variable [CompactSpace Z] [CompactSpace W] [Nonempty Z] [Nonempty W]

/-- In compact GH distance the closed radius-R ball of the split cone is R-Lipschitz in its link.
The construction keeps the horizontal coordinates, radius and vertex in one common ambient cone. -/
theorem ghDistClosedBalls_vertex_le (k : ℕ) (Z W : Type*) [MetricSpace Z] [MetricSpace W]
    [CompactSpace Z] [CompactSpace W] [Nonempty Z] [Nonempty W] (r : ℝ≥0) :
    ghDistClosedBalls (vertex : SplitCone k Z) (vertex : SplitCone k W) r ≤ r * ghDist Z W := by
  obtain ⟨a, b, ha, hb, he⟩ := ghDist_eq_hausdorffDist Z W
  let φ := fun x : closedBall (vertex : SplitCone k Z) r => mapLink a x.val
  let ψ := fun y : closedBall (vertex : SplitCone k W) r => mapLink b y.val
  have hφ : Isometry φ := (isometry_mapLink ha).comp isometry_subtype_coe
  have hψ : Isometry ψ := (isometry_mapLink hb).comp isometry_subtype_coe
  let : Nonempty (closedBall (vertex : SplitCone k Z) r) := ⟨⟨_, mem_closedBall_self r.property⟩⟩
  let : Nonempty (closedBall (vertex : SplitCone k W) r) := ⟨⟨_, mem_closedBall_self r.property⟩⟩
  let : CompactSpace (closedBall (vertex : SplitCone k Z) r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace (closedBall (vertex : SplitCone k W) r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  refine (ghDist_le_hausdorffDist hφ hψ).trans ?_
  rw [he]
  apply hausdorffDist_le_of_mem_dist (mul_nonneg r.property hausdorffDist_nonneg)
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, hd⟩ := match_mapped_point a b hausdorffDist_nonneg (link_matching ha hb) x.val
    exact ⟨_, ⟨⟨y, hy.trans_le x.property⟩, rfl⟩,
      hd.trans (mul_le_mul_of_nonneg_right x.property hausdorffDist_nonneg)⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, hx, hd⟩ := match_mapped_point b a hausdorffDist_nonneg (link_matching hb ha) y.val
    rw [hausdorffDist_comm (s := range b) (t := range a)] at hd
    exact ⟨_, ⟨⟨x, hx.trans_le y.property⟩, rfl⟩,
      hd.trans (mul_le_mul_of_nonneg_right y.property hausdorffDist_nonneg)⟩

end Metric.SplitCone
