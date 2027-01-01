/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MetricGeometry.CatZero

/-! # Four-point (tree-like) metric spaces are CAT(0); the unit tripod

Source: The Geometry and Topology Stacks Project, *CAT(κ) Spaces*
(`/threetheorems/metric-geometry/cat-spaces/`), sections "Curvature bounded above" and
"Why is a shortest path unique?"; the tripod is the basic example of a CAT(0) space that is
not a manifold.

A metric space `X` satisfies the *four-point condition* (it is *0-hyperbolic*) if for all
`x, y, z, w`
`d(x,y) + d(z,w) ≤ max (d(x,z) + d(y,w)) (d(x,w) + d(y,z))`.
Metric trees satisfy it: of the three pair-sums, the two largest are equal.

**Main result** (`isCATZero_of_fourPoint`). Every metric space with the four-point condition is
CAT(0) in the sense of `RicciFlow.MetricGeometry.CatZero.IsCATZero`. Proof. Take a geodesic
triangle `A B C` with `c = d(A,B)`, `b = d(A,C)`, `a = d(B,C)`, a point `P` on `[A,B]` with
`d(A,P) = s` and a point `Q` on `[A,C]` with `d(A,Q) = t`. Put `g = (b + c - a)/2 ≥ 0`, the
Gromov product of `B` and `C` at `A`. The four-point condition for `P, Q, B, A` and for
`B, Q, C, A` gives `d(P,Q) ≤ |s - t|`, or `g ≤ s`, `g ≤ t` and `d(P,Q) ≤ s + t - 2g`. The
Euclidean comparison distance `D` satisfies `D² - (s - t)² = s t (a² - (b - c)²)/(b c) ≥ 0`
(triangle inequality) and
`D² - (s + t - 2g)² = 4g ((s - g)(b - t) c + (t - g)(c - s) b + g (c - s)(b - t)) / (b c) ≥ 0`.
Only distances enter, so the geodesics are used only through `d(A,P) + d(P,B) = d(A,B)` and
`d(A,Q) + d(Q,C) = d(A,C)`.

**The tripod** (`Tripod`). Three copies of `[0,1]` glued at `0`. We realize it as the set of
vectors `r eᵢ` in `ℝ³` with `r ∈ [0,1]`, with the `ℓ¹` distance `∑ₖ |xₖ - yₖ|`. So
`d(r eᵢ, u eᵢ) = |r - u|` on one leg and `d(r eᵢ, u eⱼ) = r + u` for `i ≠ j`: this is the path
metric of the tripod. It satisfies the four-point condition (`Tripod.fourPoint`), hence is
CAT(0) (`Tripod.isCATZero`), and it is a geodesic space (`Tripod.isGeodesicSpace`): along a
leg move linearly, between legs pass through the hub.
-/

namespace RicciFlow.MetricGeometry.CatZeroTripod

open Set RicciFlow.MetricGeometry.CatZero

/-- The *four-point condition* (0-hyperbolicity) of a metric space: for all `x, y, z, w`,
`d(x,y) + d(z,w) ≤ max (d(x,z) + d(y,w)) (d(x,w) + d(y,z))`. -/
def FourPoint (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y z w : X, dist x y + dist z w ≤ max (dist x z + dist y w) (dist x w + dist y z)

/-- The comparison distance dominates the distance along one line. With `c = d(A,B) > 0`,
`b = d(A,C) > 0`, `a = d(B,C) ≥ |b - c|` (triangle inequality) and `s, t ≥ 0`,
`D² - (s - t)² = s t (a² - (b - c)²) / (c b) ≥ 0`, where `D² = comparisonDistSq c b a s t`. -/
theorem sq_sub_le_comparisonDistSq {a b c s t : ℝ} (hb : 0 < b) (hc : 0 < c) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (ha : |b - c| ≤ a) : (s - t) ^ 2 ≤ comparisonDistSq c b a s t := by
  have hbc : 0 < c * b := mul_pos hc hb
  have ha2 : (b - c) ^ 2 ≤ a ^ 2 := by
    rw [← sq_abs (b - c)]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [comparisonDistSq, sub_div' hbc.ne', le_div_iff₀ hbc]
  nlinarith [mul_nonneg (mul_nonneg hs ht) (sub_nonneg.2 ha2)]

/-- The comparison distance dominates the tree distance past the branch point. Let
`g = (b + c - a)/2 ≥ 0` (the Gromov product of `B, C` at `A`), and `g ≤ s ≤ c`, `g ≤ t ≤ b`. Then
`D² - (s + t - 2g)² = 4g ((s - g)(b - t) c + (t - g)(c - s) b + g (c - s)(b - t)) / (c b) ≥ 0`. -/
theorem sq_gromov_le_comparisonDistSq {a b c s t : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hsc : s ≤ c) (htb : t ≤ b) (hg0 : 0 ≤ (b + c - a) / 2) (hgs : (b + c - a) / 2 ≤ s)
    (hgt : (b + c - a) / 2 ≤ t) :
    (s + t - 2 * ((b + c - a) / 2)) ^ 2 ≤ comparisonDistSq c b a s t := by
  have hbc : 0 < c * b := mul_pos hc hb
  set g := (b + c - a) / 2 with hg
  have ha : a = b + c - 2 * g := by rw [hg]; ring
  rw [comparisonDistSq, sub_div' hbc.ne', le_div_iff₀ hbc, ha]
  have key : 0 ≤ 4 * g * ((s - g) * (b - t) * c + (t - g) * (c - s) * b
      + g * (c - s) * (b - t)) := by
    have h1 : 0 ≤ s - g := by linarith
    have h2 : 0 ≤ t - g := by linarith
    have h3 : 0 ≤ b - t := by linarith
    have h4 : 0 ≤ c - s := by linarith
    positivity
  nlinarith [key]

/-- **Four-point spaces are CAT(0).** If `X` satisfies the four-point condition `h`, then `X`
satisfies the CAT(0) comparison of `IsCATZero`. With `P = γ s`, `Q = η t`, `g = (b + c - a)/2`:
`h P Q B A` and `h B Q C A` give `d(P,Q) ≤ |s - t|`, or `g ≤ s, t` and `d(P,Q) ≤ s + t - 2g`;
`sq_sub_le_comparisonDistSq` and `sq_gromov_le_comparisonDistSq` bound both by the comparison
distance. The cases `s = 0` or `t = 0` use only the triangle inequality. -/
theorem isCATZero_of_fourPoint {X : Type*} [MetricSpace X] (h : FourPoint X) :
    IsCATZero X := by
  intro A B C γ η _ hγ hη _ s hs t ht
  have hAP := hγ.dist_source hs
  have hPB := hγ.dist_target hs
  have hAQ := hη.dist_source ht
  set P := γ s
  set Q := η t
  have hd0 : 0 ≤ dist P Q := dist_nonneg
  -- the degenerate cases `s = 0` or `t = 0`
  rcases hs.1.eq_or_lt with hs0 | hs0
  · subst hs0
    have hle : dist P Q ≤ t := by
      have := dist_triangle P A Q
      rw [dist_comm P A, hAP, hAQ] at this; linarith
    simp only [comparisonDistSq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, zero_div, sub_zero, zero_add]
    exact pow_le_pow_left₀ hd0 hle 2
  rcases ht.1.eq_or_lt with ht0 | ht0
  · subst ht0
    have hle : dist P Q ≤ s := by
      have := dist_triangle P A Q
      rw [dist_comm P A, hAP, hAQ] at this; linarith
    simp only [comparisonDistSq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_mul, zero_div, sub_zero, add_zero]
    exact pow_le_pow_left₀ hd0 hle 2
  have hQC := hη.dist_target ht
  have hc : 0 < dist A B := hs0.trans_le hs.2
  have hb : 0 < dist A C := ht0.trans_le ht.2
  have F1 := h P Q B A
  have F2 := h B Q C A
  rw [le_max_iff] at F1 F2
  have e1 : dist B A = dist A B := dist_comm _ _
  have e2 : dist Q A = dist A Q := dist_comm _ _
  have e3 : dist P A = dist A P := dist_comm _ _
  have e4 : dist Q B = dist B Q := dist_comm _ _
  have e5 : dist C A = dist A C := dist_comm _ _
  have t1 := dist_triangle A B C
  have t2 := dist_triangle A C B
  have t3 := dist_triangle B A C
  have e7 : dist C B = dist B C := dist_comm _ _
  have habs : |dist A C - dist A B| ≤ dist B C := by
    rw [abs_sub_le_iff]; constructor <;> linarith
  -- either `d(P,Q) ≤ |s - t|`, or `g ≤ s, t` and `d(P,Q) ≤ s + t - 2 g`
  set g := (dist A C + dist A B - dist B C) / 2 with hg
  have hcase : dist P Q ≤ |s - t| ∨ (g ≤ s ∧ g ≤ t ∧ dist P Q ≤ s + t - 2 * g) := by
    have hst : s - t ≤ |s - t| := le_abs_self _
    have hts : t - s ≤ |s - t| := by rw [abs_sub_comm]; exact le_abs_self _
    rcases F1 with F1 | F1
    · left; linarith
    rcases F2 with F2 | F2
    · by_cases hgs : g ≤ s
      · by_cases hgt : g ≤ t
        · right; exact ⟨hgs, hgt, by linarith⟩
        · left; linarith
      · left; linarith
    · left; linarith
  rcases hcase with hle | ⟨hgs, hgt, hle⟩
  · exact (pow_le_pow_left₀ hd0 hle 2).trans
      ((sq_abs _).le.trans (sq_sub_le_comparisonDistSq hb hc hs.1 ht.1 habs))
  · exact (pow_le_pow_left₀ hd0 hle 2).trans
      (sq_gromov_le_comparisonDistSq hb hc hs.2 ht.2 (by linarith) hgs hgt)

/-- The *unit tripod*: vectors `r eᵢ ∈ ℝ³` (`eᵢ` the standard basis vector `Pi.single i 1`)
with `0 ≤ r ≤ 1`. The hub is the zero vector, common to all three legs. -/
def Tripod : Type := {x : Fin 3 → ℝ // ∃ i : Fin 3, ∃ r ∈ Icc (0 : ℝ) 1, x = Pi.single i r}

namespace Tripod

/-- The `ℓ¹` distance `d(x,y) = ∑ₖ |xₖ - yₖ|`; on the tripod it is the path metric. -/
noncomputable instance : MetricSpace Tripod where
  dist x y := ∑ k, |x.1 k - y.1 k|
  dist_self x := by simp
  dist_comm x y := by simp only [abs_sub_comm]
  dist_triangle x y z := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => abs_sub_le _ _ _
  eq_of_dist_eq_zero {x y} h := by
    apply Subtype.ext
    funext k
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => abs_nonneg (x.1 k - y.1 k))).1 h k
      (Finset.mem_univ k)
    exact sub_eq_zero.1 (abs_eq_zero.1 this)

/-- The point `r eᵢ` of the tripod: on leg `i`, at distance `r ∈ [0,1]` from the hub. -/
def mk (i : Fin 3) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : Tripod := ⟨Pi.single i r, i, r, hr, rfl⟩

/-- The tripod distance: `|r - u|` on one leg, `r + u` through the hub between legs. -/
theorem dist_mk (i j : Fin 3) {r u : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    dist (mk i r hr) (mk j u hu) = if i = j then |r - u| else r + u := by
  change ∑ k, |(Pi.single i r : Fin 3 → ℝ) k - (Pi.single j u : Fin 3 → ℝ) k| = _
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, abs_of_nonneg hr.1, abs_of_nonneg hu.1] <;> ring

private theorem fourPoint_case1 {i j k l : Fin 3} {r₁ r₂ r₃ r₄ : ℝ}
    (hij : i = j) (s12 : 0 ≤ r₁ - r₂) (hkl : k = l) (s34 : 0 ≤ r₃ - r₄)
    (hr : 0 ≤ r₁ ∧ 0 ≤ r₂ ∧ 0 ≤ r₃ ∧ 0 ≤ r₄)
    (hB : (if i = k then |r₁ - r₃| else r₁ + r₃) + (if j = l then |r₂ - r₄| else r₂ + r₄) <
      (if i = j then |r₁ - r₂| else r₁ + r₂) + (if k = l then |r₃ - r₄| else r₃ + r₄))
    (hC : (if i = l then |r₁ - r₄| else r₁ + r₄) + (if j = k then |r₂ - r₃| else r₂ + r₃) <
      (if i = j then |r₁ - r₂| else r₁ + r₂) + (if k = l then |r₃ - r₄| else r₃ + r₄)) : False := by
  obtain ⟨p1, p2, p3, p4⟩ := hr
  have a13 := le_abs_self (r₁ - r₃)
  have b13 := neg_abs_le (r₁ - r₃)
  have a24 := le_abs_self (r₂ - r₄)
  have b24 := neg_abs_le (r₂ - r₄)
  have a14 := le_abs_self (r₁ - r₄)
  have b14 := neg_abs_le (r₁ - r₄)
  have a23 := le_abs_self (r₂ - r₃)
  have b23 := neg_abs_le (r₂ - r₃)
  rw [ite_eq_left hij, ite_eq_left hkl] at hB hC
  rw [abs_of_nonneg s12, abs_of_nonneg s34] at hB hC
  split_ifs at hB hC <;> linarith

private theorem fourPoint_case2 {i j k l : Fin 3} {r₁ r₂ r₃ r₄ : ℝ}
    (hij : i = j) (s12 : 0 ≤ r₁ - r₂) (hkl : k = l) (s34 : r₃ - r₄ ≤ 0)
    (hr : 0 ≤ r₁ ∧ 0 ≤ r₂ ∧ 0 ≤ r₃ ∧ 0 ≤ r₄)
    (hB : (if i = k then |r₁ - r₃| else r₁ + r₃) + (if j = l then |r₂ - r₄| else r₂ + r₄) <
      (if i = j then |r₁ - r₂| else r₁ + r₂) + (if k = l then |r₃ - r₄| else r₃ + r₄)) : False := by
  obtain ⟨p1, p2, p3, p4⟩ := hr
  have a13 := le_abs_self (r₁ - r₃)
  have b13 := neg_abs_le (r₁ - r₃)
  have a24 := le_abs_self (r₂ - r₄)
  have b24 := neg_abs_le (r₂ - r₄)
  have a14 := le_abs_self (r₁ - r₄)
  have b14 := neg_abs_le (r₁ - r₄)
  have a23 := le_abs_self (r₂ - r₃)
  have b23 := neg_abs_le (r₂ - r₃)
  rw [ite_eq_left hij, ite_eq_left hkl] at hB
  rw [abs_of_nonneg s12, abs_of_nonpos s34] at hB
  split_ifs at hB <;> linarith

private theorem fourPoint_case3 {i j k l : Fin 3} {r₁ r₂ r₃ r₄ : ℝ}
    (hij : i = j) (s12 : 0 ≤ r₁ - r₂) (hkl : k ≠ l)
    (hr : 0 ≤ r₁ ∧ 0 ≤ r₂ ∧ 0 ≤ r₃ ∧ 0 ≤ r₄)
    (hB : (if i = k then |r₁ - r₃| else r₁ + r₃) + (if j = l then |r₂ - r₄| else r₂ + r₄) <
      (if i = j then |r₁ - r₂| else r₁ + r₂) + (if k = l then |r₃ - r₄| else r₃ + r₄))
    (hC : (if i = l then |r₁ - r₄| else r₁ + r₄) + (if j = k then |r₂ - r₃| else r₂ + r₃) <
      (if i = j then |r₁ - r₂| else r₁ + r₂) + (if k = l then |r₃ - r₄| else r₃ + r₄)) : False := by
  obtain ⟨p1, p2, p3, p4⟩ := hr
  have a13 := le_abs_self (r₁ - r₃)
  have b13 := neg_abs_le (r₁ - r₃)
  have a24 := le_abs_self (r₂ - r₄)
  have b24 := neg_abs_le (r₂ - r₄)
  have a14 := le_abs_self (r₁ - r₄)
  have b14 := neg_abs_le (r₁ - r₄)
  have a23 := le_abs_self (r₂ - r₃)
  have b23 := neg_abs_le (r₂ - r₃)
  rw [ite_eq_left hij, ite_eq_right hkl] at hB hC
  rw [abs_of_nonneg s12] at hB hC
  split_ifs at hB hC <;> first | linarith | (subst_vars; contradiction)

private theorem fourPoint_case4 {i j k l : Fin 3} {r₁ r₂ r₃ r₄ : ℝ}
    (hij : i = j) (s12 : r₁ - r₂ ≤ 0) (hkl : k = l) (s34 : 0 ≤ r₃ - r₄)
    (hr : 0 ≤ r₁ ∧ 0 ≤ r₂ ∧ 0 ≤ r₃ ∧ 0 ≤ r₄)
    (hB : (if i = k then |r₁ - r₃| else r₁ + r₃) + (if j = l then |r₂ - r₄| else r₂ + r₄) <
      (if i = j then |r₁ - r₂| else r₁ + r₂) + (if k = l then |r₃ - r₄| else r₃ + r₄)) : False := by
  obtain ⟨p1, p2, p3, p4⟩ := hr
  have a13 := le_abs_self (r₁ - r₃)
  have b13 := neg_abs_le (r₁ - r₃)
  have a24 := le_abs_self (r₂ - r₄)
  have b24 := neg_abs_le (r₂ - r₄)
  have a14 := le_abs_self (r₁ - r₄)
  have b14 := neg_abs_le (r₁ - r₄)
  have a23 := le_abs_self (r₂ - r₃)
  have b23 := neg_abs_le (r₂ - r₃)
  rw [ite_eq_left hij, ite_eq_left hkl] at hB
  rw [abs_of_nonpos s12, abs_of_nonneg s34] at hB
  split_ifs at hB <;> linarith

private theorem fourPoint_case5 {i j k l : Fin 3} {r₁ r₂ r₃ r₄ : ℝ}
    (hij : i = j) (s12 : r₁ - r₂ ≤ 0) (hkl : k = l) (s34 : r₃ - r₄ ≤ 0)
    (hr : 0 ≤ r₁ ∧ 0 ≤ r₂ ∧ 0 ≤ r₃ ∧ 0 ≤ r₄)
    (hB : (if i = k then |r₁ - r₃| else r₁ + r₃) + (if j = l then |r₂ - r₄| else r₂ + r₄) <
      (if i = j then |r₁ - r₂| else r₁ + r₂) + (if k = l then |r₃ - r₄| else r₃ + r₄))
    (hC : (if i = l then |r₁ - r₄| else r₁ + r₄) + (if j = k then |r₂ - r₃| else r₂ + r₃) <
      (if i = j then |r₁ - r₂| else r₁ + r₂) + (if k = l then |r₃ - r₄| else r₃ + r₄)) : False := by
  obtain ⟨p1, p2, p3, p4⟩ := hr
  have a13 := le_abs_self (r₁ - r₃)
  have b13 := neg_abs_le (r₁ - r₃)
  have a24 := le_abs_self (r₂ - r₄)
  have b24 := neg_abs_le (r₂ - r₄)
  have a14 := le_abs_self (r₁ - r₄)
  have b14 := neg_abs_le (r₁ - r₄)
  have a23 := le_abs_self (r₂ - r₃)
  have b23 := neg_abs_le (r₂ - r₃)
  rw [ite_eq_left hij, ite_eq_left hkl] at hB hC
  rw [abs_of_nonpos s12, abs_of_nonpos s34] at hB hC
  split_ifs at hB hC <;> linarith

private theorem fourPoint_case6 {i j k l : Fin 3} {r₁ r₂ r₃ r₄ : ℝ}
    (hij : i = j) (s12 : r₁ - r₂ ≤ 0) (hkl : k ≠ l)
    (hr : 0 ≤ r₁ ∧ 0 ≤ r₂ ∧ 0 ≤ r₃ ∧ 0 ≤ r₄)
    (hB : (if i = k then |r₁ - r₃| else r₁ + r₃) + (if j = l then |r₂ - r₄| else r₂ + r₄) <
      (if i = j then |r₁ - r₂| else r₁ + r₂) + (if k = l then |r₃ - r₄| else r₃ + r₄))
    (hC : (if i = l then |r₁ - r₄| else r₁ + r₄) + (if j = k then |r₂ - r₃| else r₂ + r₃) <
      (if i = j then |r₁ - r₂| else r₁ + r₂) + (if k = l then |r₃ - r₄| else r₃ + r₄)) : False := by
  obtain ⟨p1, p2, p3, p4⟩ := hr
  have a13 := le_abs_self (r₁ - r₃)
  have b13 := neg_abs_le (r₁ - r₃)
  have a24 := le_abs_self (r₂ - r₄)
  have b24 := neg_abs_le (r₂ - r₄)
  have a14 := le_abs_self (r₁ - r₄)
  have b14 := neg_abs_le (r₁ - r₄)
  have a23 := le_abs_self (r₂ - r₃)
  have b23 := neg_abs_le (r₂ - r₃)
  rw [ite_eq_left hij, ite_eq_right hkl] at hB hC
  rw [abs_of_nonpos s12] at hB hC
  split_ifs at hB hC <;> first | linarith | (subst_vars; contradiction)

private theorem fourPoint_case7 {i j k l : Fin 3} {r₁ r₂ r₃ r₄ : ℝ}
    (hij : i ≠ j) (hkl : k = l) (s34 : 0 ≤ r₃ - r₄)
    (hr : 0 ≤ r₁ ∧ 0 ≤ r₂ ∧ 0 ≤ r₃ ∧ 0 ≤ r₄)
    (hB : (if i = k then |r₁ - r₃| else r₁ + r₃) + (if j = l then |r₂ - r₄| else r₂ + r₄) <
      (if i = j then |r₁ - r₂| else r₁ + r₂) + (if k = l then |r₃ - r₄| else r₃ + r₄))
    (hC : (if i = l then |r₁ - r₄| else r₁ + r₄) + (if j = k then |r₂ - r₃| else r₂ + r₃) <
      (if i = j then |r₁ - r₂| else r₁ + r₂) + (if k = l then |r₃ - r₄| else r₃ + r₄)) : False := by
  obtain ⟨p1, p2, p3, p4⟩ := hr
  have a13 := le_abs_self (r₁ - r₃)
  have b13 := neg_abs_le (r₁ - r₃)
  have a24 := le_abs_self (r₂ - r₄)
  have b24 := neg_abs_le (r₂ - r₄)
  have a14 := le_abs_self (r₁ - r₄)
  have b14 := neg_abs_le (r₁ - r₄)
  have a23 := le_abs_self (r₂ - r₃)
  have b23 := neg_abs_le (r₂ - r₃)
  rw [ite_eq_right hij, ite_eq_left hkl] at hB hC
  rw [abs_of_nonneg s34] at hB hC
  split_ifs at hB hC <;> first | linarith | (subst_vars; contradiction)

private theorem fourPoint_case8 {i j k l : Fin 3} {r₁ r₂ r₃ r₄ : ℝ}
    (hij : i ≠ j) (hkl : k = l) (s34 : r₃ - r₄ ≤ 0)
    (hr : 0 ≤ r₁ ∧ 0 ≤ r₂ ∧ 0 ≤ r₃ ∧ 0 ≤ r₄)
    (hB : (if i = k then |r₁ - r₃| else r₁ + r₃) + (if j = l then |r₂ - r₄| else r₂ + r₄) <
      (if i = j then |r₁ - r₂| else r₁ + r₂) + (if k = l then |r₃ - r₄| else r₃ + r₄))
    (hC : (if i = l then |r₁ - r₄| else r₁ + r₄) + (if j = k then |r₂ - r₃| else r₂ + r₃) <
      (if i = j then |r₁ - r₂| else r₁ + r₂) + (if k = l then |r₃ - r₄| else r₃ + r₄)) : False := by
  obtain ⟨p1, p2, p3, p4⟩ := hr
  have a13 := le_abs_self (r₁ - r₃)
  have b13 := neg_abs_le (r₁ - r₃)
  have a24 := le_abs_self (r₂ - r₄)
  have b24 := neg_abs_le (r₂ - r₄)
  have a14 := le_abs_self (r₁ - r₄)
  have b14 := neg_abs_le (r₁ - r₄)
  have a23 := le_abs_self (r₂ - r₃)
  have b23 := neg_abs_le (r₂ - r₃)
  rw [ite_eq_right hij, ite_eq_left hkl] at hB hC
  rw [abs_of_nonpos s34] at hB hC
  split_ifs at hB hC <;> first | linarith | (subst_vars; contradiction)

private theorem fourPoint_case9 {i j k l : Fin 3} {r₁ r₂ r₃ r₄ : ℝ}
    (hij : i ≠ j) (hkl : k ≠ l)
    (hr : 0 ≤ r₁ ∧ 0 ≤ r₂ ∧ 0 ≤ r₃ ∧ 0 ≤ r₄)
    (hB : (if i = k then |r₁ - r₃| else r₁ + r₃) + (if j = l then |r₂ - r₄| else r₂ + r₄) <
      (if i = j then |r₁ - r₂| else r₁ + r₂) + (if k = l then |r₃ - r₄| else r₃ + r₄))
    (hC : (if i = l then |r₁ - r₄| else r₁ + r₄) + (if j = k then |r₂ - r₃| else r₂ + r₃) <
      (if i = j then |r₁ - r₂| else r₁ + r₂) + (if k = l then |r₃ - r₄| else r₃ + r₄)) : False := by
  obtain ⟨p1, p2, p3, p4⟩ := hr
  have a13 := le_abs_self (r₁ - r₃)
  have b13 := neg_abs_le (r₁ - r₃)
  have a24 := le_abs_self (r₂ - r₄)
  have b24 := neg_abs_le (r₂ - r₄)
  have a14 := le_abs_self (r₁ - r₄)
  have b14 := neg_abs_le (r₁ - r₄)
  have a23 := le_abs_self (r₂ - r₃)
  have b23 := neg_abs_le (r₂ - r₃)
  rw [ite_eq_right hij, ite_eq_right hkl] at hB hC
  split_ifs at hB hC <;> first | linarith | (subst_vars; contradiction)

/-- The four-point condition for points `r₁ eᵢ, r₂ eⱼ, r₃ eₖ, r₄ eₗ`, written with the tripod
distance `dist_mk`. Proof by contradiction: if the left pair sum exceeded both right pair sums,
then after fixing which legs coincide and the signs of `r₁ - r₂`, `r₃ - r₄`, the bounds
`± p ≤ |p|` for the other four differences give a linear contradiction. -/
theorem fourPoint_ifs (i j k l : Fin 3) {r₁ r₂ r₃ r₄ : ℝ}
    (hr : 0 ≤ r₁ ∧ 0 ≤ r₂ ∧ 0 ≤ r₃ ∧ 0 ≤ r₄) :
    (if i = j then |r₁ - r₂| else r₁ + r₂) + (if k = l then |r₃ - r₄| else r₃ + r₄) ≤
      max ((if i = k then |r₁ - r₃| else r₁ + r₃) + (if j = l then |r₂ - r₄| else r₂ + r₄))
        ((if i = l then |r₁ - r₄| else r₁ + r₄) + (if j = k then |r₂ - r₃| else r₂ + r₃)) := by
  apply le_of_not_gt
  intro hlt
  rw [max_lt_iff] at hlt
  obtain ⟨hB, hC⟩ := hlt
  by_cases hij : i = j <;> by_cases hkl : k = l
  · rcases le_total 0 (r₁ - r₂) with s12 | s12 <;> rcases le_total 0 (r₃ - r₄) with s34 | s34
    · exact fourPoint_case1 hij s12 hkl s34 hr hB hC
    · exact fourPoint_case2 hij s12 hkl s34 hr hB
    · exact fourPoint_case4 hij s12 hkl s34 hr hB
    · exact fourPoint_case5 hij s12 hkl s34 hr hB hC
  · rcases le_total 0 (r₁ - r₂) with s12 | s12
    · exact fourPoint_case3 hij s12 hkl hr hB hC
    · exact fourPoint_case6 hij s12 hkl hr hB hC
  · rcases le_total 0 (r₃ - r₄) with s34 | s34
    · exact fourPoint_case7 hij hkl s34 hr hB hC
    · exact fourPoint_case8 hij hkl s34 hr hB hC
  · exact fourPoint_case9 hij hkl hr hB hC

/-- **The tripod satisfies the four-point condition** (it is a metric tree). -/
theorem fourPoint : FourPoint Tripod := by
  rintro ⟨_, i, r₁, h₁, rfl⟩ ⟨_, j, r₂, h₂, rfl⟩ ⟨_, k, r₃, h₃, rfl⟩ ⟨_, l, r₄, h₄, rfl⟩
  have e := fourPoint_ifs i j k l ⟨h₁.1, h₂.1, h₃.1, h₄.1⟩
  rw [← dist_mk i j h₁ h₂, ← dist_mk k l h₃ h₄, ← dist_mk i k h₁ h₃, ← dist_mk j l h₂ h₄,
    ← dist_mk i l h₁ h₄, ← dist_mk j k h₂ h₃] at e
  exact e

/-- **The unit tripod is CAT(0)**: `fourPoint` and `isCATZero_of_fourPoint`. -/
theorem isCATZero : IsCATZero Tripod := isCATZero_of_fourPoint fourPoint

/-- Points of one leg with equal heights are equal. -/
theorem mk_congr (i : Fin 3) {r r' : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hr' : r' ∈ Icc (0 : ℝ) 1)
    (h : r = r') : mk i r hr = mk i r' hr' := by subst h; rfl

/-- The hub: the height-`0` points of all legs coincide. -/
theorem mk_zero (i j : Fin 3) (h : (0 : ℝ) ∈ Icc (0 : ℝ) 1) : mk i 0 h = mk j 0 h :=
  Subtype.ext (by simp [mk])

/-- Clamping a real number into `[0,1]`. -/
theorem clamp_mem (v : ℝ) : max 0 (min 1 v) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The unit-speed path along leg `i` from height `r` towards height `u`: at time `t` it is at
height `r + t` if `r ≤ u` and `r - t` otherwise (clamped to `[0,1]` so it is defined for all
`t`; the clamp is inactive for `t ∈ [0, |r - u|]`). -/
noncomputable def legPath (i : Fin 3) (r u : ℝ) (t : ℝ) : Tripod :=
  mk i (max 0 (min 1 (if r ≤ u then r + t else r - t))) (clamp_mem _)

/-- On one leg, the distance is the difference of heights. -/
theorem dist_mk_same (i : Fin 3) {r u : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) : dist (mk i r hr) (mk i u hu) = |r - u| := by
  change ∑ k, |(Pi.single i r : Fin 3 → ℝ) k - (Pi.single i u : Fin 3 → ℝ) k| = _
  fin_cases i <;> simp [Fin.sum_univ_three]

/-- For `t ∈ [0, |r - u|]` the clamp in `legPath` is inactive. -/
theorem legPath_eq (i : Fin 3) {r u t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc 0 |r - u|) :
    ∃ h, legPath i r u t = mk i (if r ≤ u then r + t else r - t) h := by
  have hm : (if r ≤ u then r + t else r - t) ∈ Icc (0 : ℝ) 1 := by
    split_ifs with hru
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)] at ht
      exact ⟨by linarith [hr.1, ht.1], by linarith [hu.2, ht.2]⟩
    · rw [abs_of_nonneg (by linarith)] at ht
      exact ⟨by linarith [hu.1, ht.2], by linarith [hr.2, ht.1]⟩
  refine ⟨hm, mk_congr i _ hm ?_⟩
  rw [min_eq_right hm.2, max_eq_right hm.1]

/-- `legPath i r u` is a geodesic segment from `r eᵢ` to `u eᵢ`. -/
theorem legPath_isGeodesicSegment (i : Fin 3) {r u : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) : IsGeodesicSegment (legPath i r u) (mk i r hr) (mk i u hu) := by
  have hd := dist_mk_same i hr hu
  have h0 : (0 : ℝ) ∈ Icc 0 |r - u| := ⟨le_rfl, abs_nonneg _⟩
  have h1 : |r - u| ∈ Icc 0 |r - u| := ⟨abs_nonneg _, le_rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h, e⟩ := legPath_eq i hr hu h0
    rw [e]; exact mk_congr i _ _ (by split_ifs <;> ring)
  · rw [hd]
    obtain ⟨h, e⟩ := legPath_eq i hr hu h1
    rw [e]; refine mk_congr i _ _ ?_
    split_ifs with hru
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith)]; ring
  · intro a ha b hb
    rw [hd] at ha hb
    obtain ⟨h, e⟩ := legPath_eq i hr hu ha
    obtain ⟨h', e'⟩ := legPath_eq i hr hu hb
    rw [e, e', dist_mk_same]
    split_ifs
    · congr 1; ring
    · rw [← abs_neg]; congr 1; ring

/-- **The unit tripod is a geodesic space.** On one leg follow `legPath`; between legs `i ≠ j`
go from `r eᵢ` down to the hub and up to `u eⱼ` (`IsGeodesicSegment.concat`), which is a
geodesic because `d(r eᵢ, hub) + d(hub, u eⱼ) = r + u = d(r eᵢ, u eⱼ)`. -/
theorem isGeodesicSpace : IsGeodesicSpace Tripod := by
  rintro ⟨_, i, r, hr, rfl⟩ ⟨_, j, u, hu, rfl⟩
  change ∃ γ, IsGeodesicSegment γ (mk i r hr) (mk j u hu)
  by_cases hij : i = j
  · subst hij
    exact ⟨_, legPath_isGeodesicSegment i hr hu⟩
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hα := legPath_isGeodesicSegment i hr h0
    have hβ := legPath_isGeodesicSegment j h0 hu
    rw [mk_zero j i h0] at hβ
    refine ⟨_, hα.concat hβ ?_⟩
    rw [dist_mk_same, ← mk_zero j i h0]
    change |r - 0| + ∑ k, |(Pi.single j 0 : Fin 3 → ℝ) k - (Pi.single j u : Fin 3 → ℝ) k| =
      ∑ k, |(Pi.single i r : Fin 3 → ℝ) k - (Pi.single j u : Fin 3 → ℝ) k|
    fin_cases i <;> fin_cases j <;>
      simp_all [Fin.sum_univ_three, abs_of_nonneg hr.1, abs_of_nonneg hu.1] <;> ring

end Tripod

end RicciFlow.MetricGeometry.CatZeroTripod
