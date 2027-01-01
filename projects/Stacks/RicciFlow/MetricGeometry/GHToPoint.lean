/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Topology.MetricSpace.GromovHausdorff
import Mathlib.Analysis.Normed.Group.AddCircle

/-! # Gromov–Hausdorff distance to a point

Source: DG Stacks, metric geometry, *Metric convergence*, section "distance"
(`/threetheorems/metric-geometry/metric-convergence/`), and the limits section of the
metric geometry index.

For nonempty compact metric spaces `X` and `Y` write `d_GH(X, Y)` for the Gromov–Hausdorff
distance: the infimum of the Hausdorff distances between isometric copies of `X` and `Y` in a
common metric space (Mathlib's `GromovHausdorff.ghDist`). Write `diam X` for the diameter
`sup_{x, x'} d(x, x')`. The file proves:

* **Surjective distortion bound.** If `f : X → Y` is onto and
  `|d(x, x') - d(f x, f x')| ≤ ε` for all `x, x'`, then `d_GH(X, Y) ≤ ε / 2`.
* **Diameter is 2-Lipschitz.** `|diam X - diam Y| ≤ 2 d_GH(X, Y)`.
* **Distance to a point.** `d_GH(X, pt) = diam X / 2`.
* **The circle.** The circle of circumference `p > 0` with its arc-length (quotient) metric is
  at distance `p / 4` from a point, since its diameter is `p / 2`.
* **Collapse to a point.** A sequence `X_n` converges to a point in the Gromov–Hausdorff space
  if and only if `diam X_n → 0`.

The upper bound in the point formula is the distortion bound for the constant map `X → pt`,
whose distortion is `diam X`. The lower bound comes from a coupling realizing `d_GH(X, pt)`:
every point of the copy of `X` lies within `d_GH` of the single point, so two points of `X` are
at most `2 d_GH` apart.
-/

namespace RicciFlow.MetricGeometry.GHToPoint

open Set Metric

/-- **Surjective distortion bound.** Let `f : X → Y` be a surjection between nonempty compact
metric spaces whose distortion is at most `ε`, that is `|d(x, x') - d(f x, f x')| ≤ ε` for all
`x, x' ∈ X`. Then the Gromov–Hausdorff distance satisfies `d_GH(X, Y) ≤ ε / 2`.

Surjectivity makes the whole of `X` correspond to a `0`-dense subset of `Y`; the distortion
bound is the `ε₂` of Mathlib's gluing estimate `GromovHausdorff.ghDist_le_of_approx_subsets`. -/
theorem ghDist_le_of_surjective {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (f : X → Y) {ε : ℝ} (hf : Function.Surjective f)
    (hdis : ∀ x x' : X, |dist x x' - dist (f x) (f x')| ≤ ε) :
    GromovHausdorff.ghDist X Y ≤ ε / 2 := by
  have h := GromovHausdorff.ghDist_le_of_approx_subsets (s := (univ : Set X))
    (fun x => f x) (ε₁ := 0) (ε₂ := ε) (ε₃ := 0)
    (fun x => ⟨x, mem_univ x, by simp⟩)
    (fun y => by obtain ⟨x, rfl⟩ := hf y; exact ⟨⟨x, mem_univ x⟩, by simp⟩)
    (fun x y => hdis x y)
  linarith

/-- One half of the diameter estimate: `diam X ≤ diam Y + 2 d_GH(X, Y)`.
Two points of `X` are each within `d_GH + δ` of a point of `Y` in a coupling realizing the
Gromov–Hausdorff distance, and those two points of `Y` are at most `diam Y` apart. -/
theorem diam_le_diam_add_two_mul_ghDist (X : Type*) [MetricSpace X] [CompactSpace X]
    [Nonempty X] (Y : Type*) [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    diam (univ : Set X) ≤ diam (univ : Set Y) + 2 * GromovHausdorff.ghDist X Y := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hgh⟩ := GromovHausdorff.ghDist_eq_hausdorffDist X Y
  have hfin : hausdorffEDist (range Φ) (range Ψ) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (range_nonempty _) (range_nonempty _)
      (isCompact_range hΦ.continuous).isBounded (isCompact_range hΨ.continuous).isBounded
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hlt : hausdorffDist (range Φ) (range Ψ) < GromovHausdorff.ghDist X Y + δ / 2 := by
    rw [← hgh]; linarith
  have hY0 : 0 ≤ diam (univ : Set Y) := diam_nonneg
  have hgh0 : 0 ≤ GromovHausdorff.ghDist X Y := by rw [hgh]; exact hausdorffDist_nonneg
  have key : ∀ x x' : X,
      dist x x' ≤ diam (univ : Set Y) + 2 * (GromovHausdorff.ghDist X Y + δ / 2) := by
    intro x x'
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_dist_lt_of_hausdorffDist_lt (mem_range_self x) hlt hfin
    obtain ⟨_, ⟨y', rfl⟩, hy'⟩ :=
      exists_dist_lt_of_hausdorffDist_lt (mem_range_self x') hlt hfin
    have hyy : dist (Ψ y) (Ψ y') ≤ diam (univ : Set Y) := by
      rw [hΨ.dist_eq]
      exact dist_le_diam_of_mem isBounded_of_compactSpace (mem_univ _) (mem_univ _)
    calc dist x x' = dist (Φ x) (Φ x') := (hΦ.dist_eq x x').symm
      _ ≤ dist (Φ x) (Ψ y) + dist (Ψ y) (Ψ y') + dist (Ψ y') (Φ x') := dist_triangle4 _ _ _ _
      _ ≤ _ := by rw [dist_comm (Ψ y')]; linarith
  have := diam_le_of_forall_dist_le (s := (univ : Set X)) (by positivity)
    (fun x _ x' _ => key x x')
  linarith

/-- **The diameter is `2`-Lipschitz for the Gromov–Hausdorff distance.** For nonempty compact
metric spaces, `|diam X - diam Y| ≤ 2 d_GH(X, Y)`. -/
theorem abs_diam_sub_le (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (Y : Type*) [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    |diam (univ : Set X) - diam (univ : Set Y)| ≤ 2 * GromovHausdorff.ghDist X Y := by
  have h1 := diam_le_diam_add_two_mul_ghDist X Y
  have h2 := diam_le_diam_add_two_mul_ghDist Y X
  rw [show GromovHausdorff.ghDist Y X = GromovHausdorff.ghDist X Y from dist_comm _ _] at h2
  rw [abs_le]; constructor <;> linarith

/-- **Distance to a point.** A nonempty compact metric space `X` is at Gromov–Hausdorff
distance `diam X / 2` from the one-point space.

Upper bound: the constant map `X → Unit` is onto with distortion `diam X`
(`ghDist_le_of_surjective`). Lower bound: `abs_diam_sub_le`, since the point has diameter `0`. -/
theorem ghDist_unit (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X] :
    GromovHausdorff.ghDist X Unit = diam (univ : Set X) / 2 := by
  apply le_antisymm
  · refine ghDist_le_of_surjective (fun _ => ()) (fun _ => ⟨Classical.arbitrary X, rfl⟩) ?_
    intro x x'
    rw [dist_self, sub_zero, abs_of_nonneg dist_nonneg]
    exact dist_le_diam_of_mem isBounded_of_compactSpace (mem_univ _) (mem_univ _)
  · have h := abs_diam_sub_le X Unit
    have h0 : diam (univ : Set Unit) = 0 := diam_subsingleton subsingleton_of_subsingleton
    rw [h0, sub_zero, abs_of_nonneg diam_nonneg] at h
    linarith

/-- The circle `ℝ / pℤ` of circumference `p > 0`, with its quotient (arc-length) metric, has
diameter `p / 2`: two points are at most half a turn apart, and `0` and `p / 2` are exactly
half a turn apart. -/
theorem diam_addCircle (p : ℝ) [Fact (0 < p)] : diam (univ : Set (AddCircle p)) = p / 2 := by
  have hp : 0 < p := Fact.out
  apply le_antisymm
  · refine diam_le_of_forall_dist_le (by positivity) fun x _ y _ => ?_
    rw [dist_eq_norm]
    simpa [abs_of_pos hp] using AddCircle.norm_le_half_period p (x := x - y) hp.ne'
  · have h := dist_le_diam_of_mem (isBounded_of_compactSpace (s := (univ : Set (AddCircle p))))
      (mem_univ ((p / 2 : ℝ) : AddCircle p)) (mem_univ 0)
    rwa [dist_zero_right, AddCircle.norm_half_period_eq, abs_of_pos hp] at h

/-- **The circle collapses to a point at distance `p / 4`.** The circle of circumference
`p > 0` with its arc-length metric is at Gromov–Hausdorff distance `p / 4` from a point:
combine `ghDist_unit` with `diam_addCircle`. -/
theorem ghDist_addCircle_unit (p : ℝ) [Fact (0 < p)] :
    GromovHausdorff.ghDist (AddCircle p) Unit = p / 4 := by
  rw [ghDist_unit, diam_addCircle]; ring

/-- **Collapse to a point.** A sequence of nonempty compact metric spaces `X n` converges to the
one-point space in the Gromov–Hausdorff space if and only if `diam (X n) → 0`.
The distance to the point is exactly `diam (X n) / 2` by `ghDist_unit`. -/
theorem tendsto_point_iff {X : ℕ → Type*} [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, Nonempty (X n)] :
    Filter.Tendsto (fun n => GromovHausdorff.toGHSpace (X n)) Filter.atTop
        (nhds (GromovHausdorff.toGHSpace Unit)) ↔
      Filter.Tendsto (fun n => diam (univ : Set (X n))) Filter.atTop (nhds 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h : (fun n => dist (GromovHausdorff.toGHSpace (X n)) (GromovHausdorff.toGHSpace Unit)) =
      fun n => diam (univ : Set (X n)) / 2 := funext fun n => ghDist_unit (X n)
  rw [h]
  constructor
  · intro h2
    have h3 := h2.const_mul 2
    simp only [mul_zero] at h3
    refine h3.congr fun n => ?_
    ring
  · intro h2
    simpa using h2.div_const 2

end RicciFlow.MetricGeometry.GHToPoint
