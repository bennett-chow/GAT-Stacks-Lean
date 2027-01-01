/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Geometry.Euclidean.Circumcenter
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Finitely many exceptional radii for a union of disks

Source: the Cohn–Vossen lesson, events of the growing disks (`cohn-vossen.html#events`),
request #49. This is the **planar model** of that event argument. On the surface the step is
different: at a triple point the gradients of the two distance differences are independent, so
events are isolated, and compactness of the prescribed radius interval gives finiteness. The
planar circumcentre count below does not establish that surface step, nor the constancy of the
pattern between events.

Fix `N` centres `c 0, …, c (N - 1)` in the Euclidean plane `ℝ²` and grow the closed disks of
radius `s` about them. Two kinds of radius `s > 0` are exceptional.

* A *tangency radius*: `|c i − c j| = 2 s` for some `i ≠ j`. In the plane this says that the
  two closed disks touch, since the midpoint of `c i` and `c j` lies on both circles.
* A *triple-point radius*: three of the boundary circles meet in a point, that is
  `|y − c i| = |y − c j| = |y − c k| = s` for some point `y` and pairwise distinct `i, j, k`.
  A point where four or more circles meet is in particular a triple point.

We prove that, for distinct centres, there are at most `C(N, 2) + C(N, 3)` exceptional radii.

1. `tangencyRadii_finite`. Each tangency radius is half the distance of some pair of centres.
   There are `C(N, 2)` unordered pairs, so at most `C(N, 2)` tangency radii. The count holds in
   any pseudometric space, where `d(c i, c j) = 2 s` only defines a *candidate* radius: without
   a midpoint the closed balls need not touch. In `ℕ` the centres `0, 1` have distance `2 s`
   for `s = 1/2`, yet the two closed balls `{0}` and `{1}` are disjoint.
2. `triplePoint_radius_subsingleton`. Three distinct points of the plane have at most one
   common equidistance value `s`. If `y` is at distance `s` from all three, they lie on the
   circle of radius `s` about `y`, so they are not collinear (a line meets a circle in at most
   two points). Three non-collinear points span the plane, so `y` lies in their affine span and
   is their circumcentre; then `s` is the circumradius, which depends only on the triangle.
   Collinear triples have no common equidistant point at all. The dimension matters: in `ℝ³`
   every point of the line through the circumcentre perpendicular to the triangle is
   equidistant from the three vertices, so every `s` at least the circumradius occurs.
3. `eventRadii_finite`. Each triple-point radius comes from one of the `C(N, 3)` three-element
   sets of indices, and each such set gives at most one radius by step 2 (this is where the
   distinctness of the centres is used). Adding the two counts gives the bound.

So the exceptional radii cut `(0, ∞)` into finitely many open intervals. That the combinatorial
picture of the union is constant on each interval is the intended use; it is not proved here.
-/

namespace RicciFlow.Geometry.Surface

open Finset

/-- A set of reals covered by the sets `R t` for `t` in a finite family `F`, each containing at
most one element, is finite with at most `#F` elements. -/
theorem finite_ncard_le_of_subset_biUnion {ι : Type*} (F : Finset ι) (R : ι → Set ℝ)
    (hR : ∀ t ∈ F, (R t).Subsingleton) {S : Set ℝ} (hS : S ⊆ ⋃ t ∈ F, R t) :
    S.Finite ∧ S.ncard ≤ #F := by
  have hfin : (⋃ t ∈ F, R t).Finite :=
    Set.Finite.biUnion F.finite_toSet fun t ht => (hR t ht).finite
  refine ⟨hfin.subset hS, ?_⟩
  calc S.ncard ≤ (⋃ t ∈ F, R t).ncard := Set.ncard_le_ncard hS hfin
    _ ≤ ∑ t ∈ F, (R t).ncard := F.set_ncard_biUnion_le R
    _ ≤ ∑ _t ∈ F, 1 := Finset.sum_le_sum fun t ht =>
        (Set.ncard_le_one (hR t ht).finite).2 fun _ ha _ hb => hR t ht ha hb
    _ = #F := by simp

/-- **Tangency radii are finite.** In a (pseudo)metric space, let `c i` (`i < N`) be points.
A radius `s > 0` is a *(candidate) tangency radius* when `dist (c i) (c j) = 2 * s` for some
`i ≠ j`. In the plane the two closed balls then touch at the midpoint; in a general space
they need not touch at all (in `ℕ`, centres `0, 1` and `s = 1/2`). These radii form a
finite set with at most `C(N, 2)` elements: each is half the distance of an unordered pair of
indices. No distinctness of the points is needed, since
`s > 0` already forces `c i ≠ c j`. -/
theorem tangencyRadii_finite {X : Type*} [PseudoMetricSpace X] {N : ℕ} (c : Fin N → X) :
    {s : ℝ | 0 < s ∧ ∃ i j : Fin N, i ≠ j ∧ dist (c i) (c j) = 2 * s}.Finite ∧
      {s : ℝ | 0 < s ∧ ∃ i j : Fin N, i ≠ j ∧ dist (c i) (c j) = 2 * s}.ncard ≤ N.choose 2 := by
  classical
  refine finite_ncard_le_of_subset_biUnion (powersetCard 2 univ)
    (fun t => {s : ℝ | ∀ i ∈ t, ∀ j ∈ t, i ≠ j → dist (c i) (c j) = 2 * s}) ?_ ?_ |>.imp id ?_
  · intro t ht
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (mem_powersetCard.1 ht).2
    intro s hs s' hs'
    have h1 := hs a (by simp) b (by simp) hab
    have h2 := hs' a (by simp) b (by simp) hab
    linarith
  · rintro s ⟨-, i, j, hij, hd⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨{i, j}, mem_powersetCard.2 ⟨subset_univ _, card_pair hij⟩, ?_⟩
    intro x hx y hy hxy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hd
    · rwa [dist_comm]
    · exact absurd rfl hxy
  · intro h; simpa using h

/-- **At most one triple-point radius per triangle.** For three distinct points `p₁, p₂, p₃` of
the Euclidean plane, there is at most one `s` such that some point `y` is at distance `s` from
all three. Such a `y` puts the three points on one circle, so they are affinely independent;
they then span the plane, so `y` is the circumcentre and `s` the circumradius. Distinctness is
needed: if `p₁ = p₂ ≠ p₃`, every point of the perpendicular bisector of `p₁ p₃` works. -/
theorem triplePoint_radius_subsingleton (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2))
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃) :
    {s : ℝ | ∃ y : EuclideanSpace ℝ (Fin 2),
      dist y p₁ = s ∧ dist y p₂ = s ∧ dist y p₃ = s}.Subsingleton := by
  rintro s ⟨y, hy₁, hy₂, hy₃⟩ s' ⟨y', hy₁', hy₂', hy₃'⟩
  have hcos : EuclideanGeometry.Cospherical
      ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine ⟨y, s, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro p (rfl | rfl | rfl) <;> rwa [dist_comm]
  have hind := hcos.affineIndependent_of_ne h₁₂ h₁₃ h₂₃
  let T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 := ⟨![p₁, p₂, p₃], hind⟩
  have htop : affineSpan ℝ (Set.range T.points) = ⊤ := by
    rw [hind.affineSpan_eq_top_iff_card_eq_finrank_add_one]
    simp
  have key : ∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
      dist z p₁ = r → dist z p₂ = r → dist z p₃ = r → r = T.circumradius := by
    intro z r h1 h2 h3
    refine T.eq_circumradius_of_dist_eq (p := z) (by rw [htop]; exact AffineSubspace.mem_top _ _ _)
      ?_
    intro i
    fin_cases i <;> simp only [T] <;> rw [dist_comm] <;> simpa
  rw [key y s hy₁ hy₂ hy₃, key y' s' hy₁' hy₂' hy₃']

/-- **Finitely many exceptional radii.** Let `c` be an injective family of `N` centres in the
Euclidean plane. The radii `s > 0` at which two disks of radius `s` are tangent
(`dist (c i) (c j) = 2 * s`, `i ≠ j`) or three boundary circles of radius `s` pass through one
point `y` (pairwise distinct `i, j, k`) form a finite set with at most `C(N, 2) + C(N, 3)`
elements. Injectivity of `c` is used for the triple points: two equal centres would make every
large radius a triple-point radius once a third centre is present. -/
theorem eventRadii_finite {N : ℕ} (c : Fin N → EuclideanSpace ℝ (Fin 2))
    (hc : Function.Injective c) :
    ({s : ℝ | 0 < s ∧ ∃ i j : Fin N, i ≠ j ∧ dist (c i) (c j) = 2 * s} ∪
        {s : ℝ | 0 < s ∧ ∃ i j k : Fin N, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
          ∃ y : EuclideanSpace ℝ (Fin 2),
            dist y (c i) = s ∧ dist y (c j) = s ∧ dist y (c k) = s}).Finite ∧
      ({s : ℝ | 0 < s ∧ ∃ i j : Fin N, i ≠ j ∧ dist (c i) (c j) = 2 * s} ∪
        {s : ℝ | 0 < s ∧ ∃ i j k : Fin N, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
          ∃ y : EuclideanSpace ℝ (Fin 2),
            dist y (c i) = s ∧ dist y (c j) = s ∧ dist y (c k) = s}).ncard ≤
        N.choose 2 + N.choose 3 := by
  classical
  set A := {s : ℝ | 0 < s ∧ ∃ i j : Fin N, i ≠ j ∧ dist (c i) (c j) = 2 * s}
  set B := {s : ℝ | 0 < s ∧ ∃ i j k : Fin N, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    ∃ y : EuclideanSpace ℝ (Fin 2), dist y (c i) = s ∧ dist y (c j) = s ∧ dist y (c k) = s}
  obtain ⟨hAf, hAc⟩ := tangencyRadii_finite c
  have hB : B.Finite ∧ B.ncard ≤ #(powersetCard 3 (univ : Finset (Fin N))) := by
    refine finite_ncard_le_of_subset_biUnion (powersetCard 3 univ)
      (fun t => {s : ℝ | ∃ y : EuclideanSpace ℝ (Fin 2), ∀ i ∈ t, dist y (c i) = s}) ?_ ?_
    · intro t ht
      obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := Finset.card_eq_three.1 (mem_powersetCard.1 ht).2
      refine (triplePoint_radius_subsingleton (c a) (c b) (c d) (hc.ne hab) (hc.ne had)
        (hc.ne hbd)).anti ?_
      rintro s ⟨y, hy⟩
      exact ⟨y, hy a (by simp), hy b (by simp), hy d (by simp)⟩
    · rintro s ⟨-, i, j, k, hij, hik, hjk, y, hi, hj, hk⟩
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨{i, j, k}, mem_powersetCard.2 ⟨subset_univ _, card_eq_three.2
        ⟨i, j, k, hij, hik, hjk, rfl⟩⟩, y, ?_⟩
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
  rw [card_powersetCard, card_univ, Fintype.card_fin] at hB
  refine ⟨hAf.union hB.1, ?_⟩
  calc (A ∪ B).ncard ≤ A.ncard + B.ncard := Set.ncard_union_le A B
    _ ≤ N.choose 2 + N.choose 3 := Nat.add_le_add hAc hB.2

end RicciFlow.Geometry.Surface
