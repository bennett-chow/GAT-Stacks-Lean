/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Convex.StrictConvexBetween

/-! # Shortest paths in a CAT(0) space are unique

Source: The Geometry and Topology Stacks Project, *CAT(κ) Spaces*
(`/threetheorems/metric-geometry/cat-spaces/`), sections "Curvature bounded above" and
"Why is a shortest path unique?".

Let `X` be a metric space. A *geodesic segment* from `x` to `y` is a curve
`γ : [0, d(x,y)] → X` with `d(γ s, γ t) = |s - t|`, `γ 0 = x` and `γ (d(x,y)) = y`; it is
parametrized by distance from `x` and has length `d(x,y)`, so it is a shortest path.

**CAT(0) comparison.** Take a geodesic triangle with vertices `A, B, C`, and a point `P` on the
side from `A` to `B` at distance `s` from `A` and a point `Q` on the side from `A` to `C` at
distance `t` from `A`. Draw the Euclidean triangle `Ā B̄ C̄` with the same side lengths
`c = d(A,B)`, `b = d(A,C)`, `a = d(B,C)`, and the corresponding points `P̄, Q̄`. The law of cosines
at `Ā` gives
`|P̄ - Q̄|² = s² + t² - s t (b² + c² - a²) / (b c)`.
The space is CAT(0) if `d(P,Q) ≤ |P̄ - Q̄|` for every such triangle and every such pair. Any two
points on two sides share a vertex of the triangle, and two points on one side are at their
Euclidean distance, so measuring from a common vertex covers every pair. We state the comparison
with this explicit formula (`comparisonDistSq`) instead of constructing triangles in `ℝ²`;
`comparisonDistSq_eq_norm_sq` checks that it is the Euclidean squared distance.

**Main result** (`eqOn_of_isGeodesicSegment`). In a CAT(0) space two geodesic segments from `x`
to `y` agree at every distance from `x`. Proof, as on the page: fix `z = γ₁ s`. The two pieces of
`γ₁` and the whole of `γ₂` bound a triangle `x z y` with `d(x,z) + d(z,y) = d(x,y)`, so its
comparison triangle is degenerate. The partner of `γ₂ s` coincides with the partner of `z`, so the
comparison forces `d(γ₁ s, γ₂ s) ≤ 0`.

Consequences: in a geodesic CAT(0) space every point `z` with `d(x,z) + d(z,y) = d(x,y)` lies on
the geodesic from `x` to `y`, so midpoints are unique (`eq_of_isMidpoint`). Every real inner
product space is CAT(0) (`isCATZero_of_innerProductSpace`), so the definition is not vacuous.
-/

namespace RicciFlow.MetricGeometry.CatZero

open Set

variable {X : Type*} [MetricSpace X]

/-- `γ` is a *geodesic segment* (a minimizing segment) from `x` to `y`: on the parameter interval
`[0, d(x,y)]` it is an isometric embedding, `d(γ s, γ t) = |s - t|`, and it starts at `x` and ends
at `y`. So `γ s` is the point of the segment at distance `s` from `x`. Values of `γ` outside
`[0, d(x,y)]` play no role. `isGeodesicSegment_iff_isometry` restates this as an isometry from the
interval. -/
structure IsGeodesicSegment (γ : ℝ → X) (x y : X) : Prop where
  /-- The segment starts at `x`. -/
  source : γ 0 = x
  /-- The segment ends at `y`, at parameter `d(x,y)`. -/
  target : γ (dist x y) = y
  /-- Parameters `s, t` in `[0, d(x,y)]` go to points at distance `|s - t|`. -/
  dist_eq : ∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y), dist (γ s) (γ t) = |s - t|

/-- The squared Euclidean comparison distance. In a Euclidean triangle `Ā B̄ C̄` with side lengths
`|Ā B̄| = dAB`, `|Ā C̄| = dAC`, `|B̄ C̄| = dBC`, let `P̄` lie on `Ā B̄` at distance `s` from `Ā` and
`Q̄` lie on `Ā C̄` at distance `t` from `Ā`. The law of cosines with
`cos ∠Ā = (dAB² + dAC² - dBC²) / (2 dAB dAC)` gives
`|P̄ - Q̄|² = s² + t² - s t (dAB² + dAC² - dBC²) / (dAB dAC)`.
If `dAB = 0` or `dAC = 0`, Lean's convention `r / 0 = 0` drops the last term; then `s = 0` or
`t = 0` for points on the sides, and the formula is still the correct `t²` or `s²`. -/
noncomputable def comparisonDistSq (dAB dAC dBC s t : ℝ) : ℝ :=
  s ^ 2 + t ^ 2 - s * t * (dAB ^ 2 + dAC ^ 2 - dBC ^ 2) / (dAB * dAC)

/-- The CAT(0) condition for a metric space `X`. For every geodesic triangle, given by geodesic
segments `γ` from `A` to `B`, `η` from `A` to `C` and `ζ` from `B` to `C`, and every pair of
points `P = γ s` and `Q = η t` on the two sides at `A`, the distance `d(P,Q)` is at most the
distance of the corresponding points of the Euclidean comparison triangle:
`d(P,Q)² ≤ comparisonDistSq (d(A,B)) (d(A,C)) (d(B,C)) s t`.
The third side `ζ` is required to exist but does not enter the inequality. Relabelling the
vertices covers every pair of points on two different sides. -/
def IsCATZero (X : Type*) [MetricSpace X] : Prop :=
  ∀ (A B C : X) (γ η ζ : ℝ → X), IsGeodesicSegment γ A B → IsGeodesicSegment η A C →
    IsGeodesicSegment ζ B C →
    ∀ s ∈ Icc 0 (dist A B), ∀ t ∈ Icc 0 (dist A C),
      dist (γ s) (η t) ^ 2 ≤ comparisonDistSq (dist A B) (dist A C) (dist B C) s t

namespace IsGeodesicSegment

variable {γ : ℝ → X} {x y : X}

/-- The point at parameter `t` is at distance `t` from the start `x`. -/
theorem dist_source (h : IsGeodesicSegment γ x y) {t : ℝ} (ht : t ∈ Icc 0 (dist x y)) :
    dist x (γ t) = t := by
  have h0 : (0 : ℝ) ∈ Icc 0 (dist x y) := ⟨le_rfl, dist_nonneg⟩
  rw [← h.source, h.dist_eq 0 h0 t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]

/-- The point at parameter `t` is at distance `d(x,y) - t` from the end `y`. -/
theorem dist_target (h : IsGeodesicSegment γ x y) {t : ℝ} (ht : t ∈ Icc 0 (dist x y)) :
    dist (γ t) y = dist x y - t := by
  have h1 : dist x y ∈ Icc 0 (dist x y) := ⟨dist_nonneg, le_rfl⟩
  rw [← h.target, h.dist_eq t ht _ h1, h.target, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]

/-- The initial piece of a geodesic segment from `x` to `y`, up to parameter `t`, is a geodesic
segment from `x` to `γ t` (same curve, shorter parameter interval `[0, t]`). -/
theorem restrict (h : IsGeodesicSegment γ x y) {t : ℝ} (ht : t ∈ Icc 0 (dist x y)) :
    IsGeodesicSegment γ x (γ t) := by
  have hd : dist x (γ t) = t := h.dist_source ht
  have hsub : Icc 0 (dist x (γ t)) ⊆ Icc 0 (dist x y) := by
    rw [hd]; exact Icc_subset_Icc le_rfl ht.2
  exact ⟨h.source, by rw [hd], fun a ha b hb => h.dist_eq a (hsub ha) b (hsub hb)⟩

/-- The final piece of a geodesic segment from `x` to `y`, from parameter `t` on, is a geodesic
segment from `γ t` to `y` after shifting the parameter by `t`. -/
theorem shift (h : IsGeodesicSegment γ x y) {t : ℝ} (ht : t ∈ Icc 0 (dist x y)) :
    IsGeodesicSegment (fun u => γ (t + u)) (γ t) y := by
  have hd : dist (γ t) y = dist x y - t := h.dist_target ht
  have hmem : ∀ u ∈ Icc 0 (dist (γ t) y), t + u ∈ Icc 0 (dist x y) := by
    intro u hu
    rw [hd] at hu
    exact ⟨by linarith [ht.1, hu.1], by linarith [hu.2]⟩
  refine ⟨by simp, ?_, fun a ha b hb => ?_⟩
  · simp only [hd, add_sub_cancel]
    exact h.target
  · rw [h.dist_eq _ (hmem a ha) _ (hmem b hb)]
    congr 1
    ring

end IsGeodesicSegment

/-- The definition agrees with "an isometry from `[0, d(x,y)]` with the right endpoints". -/
theorem isGeodesicSegment_iff_isometry {γ : ℝ → X} {x y : X} :
    IsGeodesicSegment γ x y ↔
      γ 0 = x ∧ γ (dist x y) = y ∧ Isometry (fun p : Icc 0 (dist x y) => γ p) := by
  rw [isometry_iff_dist_eq]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, h1, fun a b => ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    exact h2 a a.2 b b.2
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, h1, fun a ha b hb => ?_⟩
    have := h2 ⟨a, ha⟩ ⟨b, hb⟩
    rwa [Subtype.dist_eq, Real.dist_eq] at this

/-- **Shortest paths in a CAT(0) space are unique.** If `X` is CAT(0) and `γ₁, γ₂` are geodesic
segments from `x` to `y`, then `γ₁ s = γ₂ s` for every `s ∈ [0, d(x,y)]`.

Proof. Fix `s` and `z = γ₁ s`, so `d(x,z) = s` and `d(z,y) = d(x,y) - s`. Apply the CAT(0)
condition (`hX`) to the triangle `x z y` with sides `γ₁` on `[0,s]` (`restrict`), `γ₂`, and the
shifted rest of `γ₁` (`shift`), at the points `z = γ₁ s` and `γ₂ s`, both at distance `s` from
`x`. The comparison bound is `s² + s² - s·s·(s² + d² - (d - s)²)/(s d) = 2s² - 2s² = 0` for
`d = d(x,y)` and `s > 0`, so `d(γ₁ s, γ₂ s) = 0`. For `s = 0` both points are `x`. -/
theorem eqOn_of_isGeodesicSegment (hX : IsCATZero X) {x y : X} {γ₁ γ₂ : ℝ → X}
    (h₁ : IsGeodesicSegment γ₁ x y) (h₂ : IsGeodesicSegment γ₂ x y) :
    EqOn γ₁ γ₂ (Icc 0 (dist x y)) := by
  intro s hs
  have hxz : dist x (γ₁ s) = s := h₁.dist_source hs
  have hzy : dist (γ₁ s) y = dist x y - s := h₁.dist_target hs
  have hs' : s ∈ Icc 0 (dist x (γ₁ s)) := by rw [hxz]; exact ⟨hs.1, le_rfl⟩
  have key := hX x (γ₁ s) y γ₁ γ₂ _ (h₁.restrict hs) h₂ (h₁.shift hs) s hs' s hs
  have hzero : comparisonDistSq (dist x (γ₁ s)) (dist x y) (dist (γ₁ s) y) s s = 0 := by
    rw [hxz, hzy, comparisonDistSq]
    rcases hs.1.eq_or_lt with h0 | h0
    · subst h0; simp
    · have hd : dist x y ≠ 0 := (h0.trans_le hs.2).ne'
      field_simp
      ring
  rw [hzero] at key
  exact dist_eq_zero.1 ((sq_nonpos_iff _).1 key)


/-- `X` is a *geodesic space*: any two points are joined by a geodesic segment. -/
def IsGeodesicSpace (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X, IsGeodesicSegment γ x y

/-- Concatenation. If `z` lies metrically between `x` and `y`, `d(x,z) + d(z,y) = d(x,y)`, then
following a geodesic segment from `x` to `z` and then one from `z` to `y` gives a geodesic segment
from `x` to `y`. For parameters on opposite sides of `d(x,z)` the triangle inequality through `z`
gives `≤` and the triangle inequality from `x` to `y` gives `≥`. -/
theorem IsGeodesicSegment.concat {α β : ℝ → X} {x z y : X} (hα : IsGeodesicSegment α x z)
    (hβ : IsGeodesicSegment β z y) (hz : dist x z + dist z y = dist x y) :
    IsGeodesicSegment (fun t => if t ≤ dist x z then α t else β (t - dist x z)) x y := by
  set r := dist x z with hr
  set δ : ℝ → X := fun t => if t ≤ r then α t else β (t - r) with hδ
  have hr0 : 0 ≤ r := dist_nonneg
  have hr' : 0 ≤ dist z y := dist_nonneg
  -- distance along `δ` for `a ≤ b`
  have key : ∀ a ∈ Icc 0 (dist x y), ∀ b ∈ Icc 0 (dist x y), a ≤ b → dist (δ a) (δ b) = b - a := by
    intro a ha b hb hab
    by_cases har : a ≤ r
    · by_cases hbr : b ≤ r
      · simp only [hδ, har, hbr, ite_true]
        rw [hα.dist_eq a ⟨ha.1, har⟩ b ⟨hb.1, hbr⟩, abs_sub_comm, abs_of_nonneg (by linarith)]
      · replace hbr := lt_of_not_ge hbr
        simp only [hδ, har, hbr.not_ge, ite_true, ite_false]
        have hbm : b - r ∈ Icc 0 (dist z y) := ⟨by linarith, by linarith [hb.2]⟩
        have h1 := hα.dist_target ⟨ha.1, har⟩
        have h2 := hβ.dist_source hbm
        have h3 := hβ.dist_target hbm
        have h4 := hα.dist_source ⟨ha.1, har⟩
        apply le_antisymm
        · calc dist (α a) (β (b - r)) ≤ dist (α a) z + dist z (β (b - r)) := dist_triangle _ _ _
            _ = b - a := by rw [h1, h2]; ring
        · have t1 := dist_triangle x (α a) y
          have t2 := dist_triangle (α a) (β (b - r)) y
          linarith
    · have hbr : ¬ b ≤ r := fun h => har (hab.trans h)
      replace har := lt_of_not_ge har
      simp only [hδ, har.not_ge, hbr, ite_false]
      rw [hβ.dist_eq (a - r) ⟨by linarith, by linarith [ha.2]⟩ (b - r)
        ⟨by linarith, by linarith [hb.2]⟩, abs_sub_comm, abs_of_nonneg (by linarith)]
      ring
  refine ⟨by simp [hδ, hr0, hα.source], ?_, fun a ha b hb => ?_⟩
  · by_cases hd : dist x y ≤ r
    · have hzy : dist z y = 0 := by linarith
      have hxy : dist x y = r := by linarith
      simp only [hδ, hd, ite_true]
      rw [hxy, hr, hα.target]
      exact dist_eq_zero.1 hzy
    · simp only [hδ, hd, ite_false]
      have : dist x y - r = dist z y := by linarith
      rw [this, hβ.target]
  · rcases le_total a b with hab | hab
    · rw [key a ha b hb hab, abs_sub_comm, abs_of_nonneg (by linarith)]
    · rw [dist_comm, key b hb a ha hab, abs_of_nonneg (by linarith)]

/-- In a geodesic CAT(0) space, a point `z` with `d(x,z) + d(z,y) = d(x,y)` lies on every geodesic
segment `γ` from `x` to `y`, at parameter `d(x,z)`. The geodesic-space hypothesis `hG` supplies
segments `x → z` and `z → y`; their concatenation is a segment from `x` to `y`, equal to `γ` by
`eqOn_of_isGeodesicSegment` (which uses `hX`). -/
theorem apply_dist_eq_of_dist_add_dist_eq (hX : IsCATZero X) (hG : IsGeodesicSpace X)
    {x y z : X} {γ : ℝ → X} (hγ : IsGeodesicSegment γ x y)
    (hz : dist x z + dist z y = dist x y) : γ (dist x z) = z := by
  obtain ⟨α, hα⟩ := hG x z
  obtain ⟨β, hβ⟩ := hG z y
  have hδ := hα.concat hβ hz
  have hmem : dist x z ∈ Icc 0 (dist x y) :=
    ⟨dist_nonneg, by linarith [dist_nonneg (x := z) (y := y)]⟩
  rw [← eqOn_of_isGeodesicSegment hX hδ hγ hmem]
  simp [hα.target]

/-- **Midpoints are unique** in a geodesic CAT(0) space: if `m` and `m'` are both at distance
`d(x,y)/2` from `x` and from `y`, then `m = m'`. Both lie on one geodesic segment from `x` to `y`
at the same parameter. Without `hG` this fails: a four-point space with `d(x,y) = 2` and all other
distances `1` has no nonconstant geodesics, so it is vacuously CAT(0), but has two midpoints. -/
theorem eq_of_isMidpoint (hX : IsCATZero X) (hG : IsGeodesicSpace X) {x y m m' : X}
    (hxm : dist x m = dist x y / 2) (hmy : dist m y = dist x y / 2)
    (hxm' : dist x m' = dist x y / 2) (hm'y : dist m' y = dist x y / 2) : m = m' := by
  obtain ⟨γ, hγ⟩ := hG x y
  have h1 := apply_dist_eq_of_dist_add_dist_eq hX hG hγ (z := m) (by rw [hxm, hmy]; ring)
  have h2 := apply_dist_eq_of_dist_add_dist_eq hX hG hγ (z := m') (by rw [hxm', hm'y]; ring)
  rw [hxm] at h1
  rw [hxm'] at h2
  rw [← h1, ← h2]

/-- The comparison formula is the Euclidean squared distance. Put `Ā = 0`, `B̄ = u`, `C̄ = v` in a
real inner product space (for example the plane), with `u, v ≠ 0`. The point of `[0, u]` at
distance `s` from `0` is `(s/‖u‖) u` and the point of `[0, v]` at distance `t` is `(t/‖v‖) v`;
their squared distance is `comparisonDistSq ‖u‖ ‖v‖ ‖u - v‖ s t`. This uses
`2⟪u, v⟫ = ‖u‖² + ‖v‖² - ‖u - v‖²`. -/
theorem comparisonDistSq_eq_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (hu : u ≠ 0) (hv : v ≠ 0) (s t : ℝ) :
    comparisonDistSq ‖u‖ ‖v‖ ‖u - v‖ s t = ‖(s / ‖u‖) • u - (t / ‖v‖) • v‖ ^ 2 := by
  have hu' : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  rw [comparisonDistSq, norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a real inner product space a geodesic segment from `A` to `B` is the straight segment:
`γ s = A + (s / d(A,B)) (B - A)` for `s ∈ [0, d(A,B)]`. Equality `d(A, γ s) + d(γ s, B) = d(A,B)`
in a strictly convex space puts `γ s` on the segment `[A, B]`, and `d(A, γ s) = s` fixes where. -/
theorem IsGeodesicSegment.eq_affine {γ : ℝ → E} {A B : E} (h : IsGeodesicSegment γ A B)
    {s : ℝ} (hs : s ∈ Icc 0 (dist A B)) :
    γ s = A + (s / dist A B) • (B - A) := by
  have hbtw : Wbtw ℝ A (γ s) B := by
    rw [← dist_add_dist_eq_iff, h.dist_source hs, h.dist_target hs]
    ring
  obtain ⟨τ, hτ, hτs⟩ := hbtw
  have hd : dist A (γ s) = s := h.dist_source hs
  rw [← hτs, dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg hτ.1] at hd
  rw [← hτs, AffineMap.lineMap_apply_module', add_comm]
  rcases (dist_nonneg (x := A) (y := B)).eq_or_lt with h0 | h0
  · have hAB : B - A = 0 := by
      rw [sub_eq_zero]; exact (dist_eq_zero.1 h0.symm).symm
    simp [hAB]
  · rw [← hd, mul_div_cancel_right₀ _ h0.ne']

/-- Every real inner product space (in particular the Euclidean plane) is CAT(0), with equality in
the comparison: geodesic segments are straight (`eq_affine`), so a geodesic triangle is its own
comparison triangle (`comparisonDistSq_eq_norm_sq`). This shows `IsCATZero` is not vacuous. -/
theorem isCATZero_of_innerProductSpace : IsCATZero E := by
  intro A B C γ η ζ hγ hη _ s hs t ht
  rcases hs.1.eq_or_lt with hs0 | hs0
  · subst hs0
    rw [hγ.source, hη.dist_source ht]
    simp [comparisonDistSq]
  rcases ht.1.eq_or_lt with ht0 | ht0
  · subst ht0
    rw [hη.source, dist_comm, hγ.dist_source hs]
    simp [comparisonDistSq]
  have hB : B - A ≠ 0 := by
    rw [sub_ne_zero]; rintro rfl; simp at hs; linarith
  have hC : C - A ≠ 0 := by
    rw [sub_ne_zero]; rintro rfl; simp at ht; linarith
  have e1 : dist A B = ‖B - A‖ := dist_eq_norm' A B
  have e2 : dist A C = ‖C - A‖ := dist_eq_norm' A C
  have e3 : dist B C = ‖(B - A) - (C - A)‖ := by rw [sub_sub_sub_cancel_right, dist_eq_norm]
  rw [hγ.eq_affine hs, hη.eq_affine ht, dist_eq_norm, add_sub_add_left_eq_sub, e1, e2, e3,
    comparisonDistSq_eq_norm_sq _ _ hB hC]

end RicciFlow.MetricGeometry.CatZero
