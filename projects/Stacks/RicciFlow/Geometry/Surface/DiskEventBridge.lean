/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Geometry.Surface.DiskEventRadii
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# From pairs of reals to the Euclidean plane: event radii and disk unions

Source: the Cohn–Vossen lesson, events of the growing disks and the polar argument
(`cohn-vossen.html#events`, `cohn-vossen.html#polar`), request #49.

Two earlier files describe the plane differently.

* `DiskEventRadii.lean` (#347) works in `EuclideanSpace ℝ (Fin 2)`, whose distance is the
  Euclidean one: `dist x y = √((x 0 − y 0)² + (x 1 − y 1)²)`.
* `DiskUnionWindow.lean` (#351) works in `ℝ × ℝ` and writes every disk condition by hand as
  `(p.1 − (c i).1)² + (p.2 − (c i).2)² < s²`.

The bridge is needed because the default distance on `ℝ × ℝ` is **not** Euclidean: Mathlib gives
a product of metric spaces the maximum metric `max |x₁ − y₁| |x₂ − y₂|`, whose balls are squares.
So `tangencyRadii_finite`, whose count holds in every pseudometric space, applied to `ℝ × ℝ`
directly counts touching squares, not touching disks. In a general space the count bounds the
candidate radii `d(c i, c j)/2`; contact at that radius needs a midpoint. Both the Euclidean and
the maximum metric on the plane admit midpoints, so in either the balls do touch there.

We use the map `prodToEuclidean : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)`, `(x, y) ↦ (x, y)`, which
sends the pair to the vector with the same two entries.

1. `dist_prodToEuclidean_sq`, `dist_prodToEuclidean`: the Euclidean distance of the images is
   given by the usual formula `|e p − e q|² = (p.1 − q.1)² + (p.2 − q.2)²`.
2. `prodToEuclidean_bijective`: the map is a bijection.
3. `eventRadii_prod_eq`: the tangency and triple-point radii written in the coordinates of #351
   are exactly the event radii of #347 for the centres `e (c i)`. For `s > 0` and a distance
   `d ≥ 0`, `d = 2 s` holds if and only if `d² = (2 s)²`, and `d = s` if and only if `d² = s²`;
   a common point `y` of three circles may be taken in either model because `e` is onto.
4. `eventRadii_prod_finite`: hence, for distinct centres in `ℝ × ℝ`, there are at most
   `C(N, 2) + C(N, 3)` event radii.
5. `diskUnion_prod_eq_preimage`, `volume_diskUnion_prod`: for `s ≥ 0` the union of open
   `s`-disks written in coordinates is the preimage under `e` of the union of Euclidean balls,
   and `e` preserves Lebesgue measure, so the area `A(s)` of #351 equals the volume of the union
   of the Euclidean balls.
6. `equilateral_eventRadii`: for the centres `(0, 0)`, `(2, 0)`, `(1, √3)` of an equilateral
   triangle of side `2`, the event radii are exactly `1` (the three disks touch in pairs) and
   `2 / √3` (the circumradius, where the three circles pass through the centre
   `(1, 1 / √3)` of the triangle).

That the picture of the union is combinatorially constant between consecutive event radii is
the intended use of the finiteness; it is not proved here.
-/

namespace RicciFlow.Geometry.Surface

open MeasureTheory

/-- The pair `(x, y)` viewed as the vector with entries `x, y` of the Euclidean plane
`EuclideanSpace ℝ (Fin 2)`. Unlike `ℝ × ℝ`, whose default distance is the maximum of the
coordinate distances, the target carries the Euclidean distance. -/
noncomputable def prodToEuclidean (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p.1, p.2]

/-- **Squared Euclidean distance in coordinates.** The squared Euclidean distance between the
images of two pairs is the sum of the squared coordinate differences. -/
theorem dist_prodToEuclidean_sq (p q : ℝ × ℝ) :
    dist (prodToEuclidean p) (prodToEuclidean q) ^ 2 = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [prodToEuclidean, Real.dist_eq, sq_abs]

/-- **Euclidean distance in coordinates.** The Euclidean distance between the images of two
pairs is `√((p.1 − q.1)² + (p.2 − q.2)²)`. -/
theorem dist_prodToEuclidean (p q : ℝ × ℝ) :
    dist (prodToEuclidean p) (prodToEuclidean q) =
      Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
  rw [← dist_prodToEuclidean_sq, Real.sqrt_sq dist_nonneg]

/-- **The coordinate map is a bijection.** Every vector of `EuclideanSpace ℝ (Fin 2)` is the
image of exactly one pair, namely of its two entries. In particular `prodToEuclidean ∘ c` is
injective whenever `c` is. -/
theorem prodToEuclidean_bijective : Function.Bijective prodToEuclidean := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun x => (x 0, x 1), fun p => by
    simp [prodToEuclidean], fun x => ?_⟩
  ext i
  fin_cases i <;> simp [prodToEuclidean]

/-- **Event radii in coordinates are the Euclidean event radii.** For centres `c i` in `ℝ × ℝ`
(no distinctness needed), the tangency radii `s > 0` with `(2 s)²` equal to the squared distance
of two centres, together with the triple-point radii `s > 0` at which three circles
`(y.1 − (c i).1)² + (y.2 − (c i).2)² = s²` about distinct indices share a point `y`, form the
same set as the event radii of `eventRadii_finite` for the Euclidean centres
`prodToEuclidean (c i)`. Positivity of `s` lets us take square roots: `d = 2 s ↔ d² = (2 s)²`
and `d = s ↔ d² = s²` for `d ≥ 0`; surjectivity of `prodToEuclidean` lets the point `y` range
over either model. -/
theorem eventRadii_prod_eq {N : ℕ} (c : Fin N → ℝ × ℝ) :
    {s : ℝ | 0 < s ∧ ∃ i j : Fin N, i ≠ j ∧
        ((c i).1 - (c j).1) ^ 2 + ((c i).2 - (c j).2) ^ 2 = (2 * s) ^ 2} ∪
      {s : ℝ | 0 < s ∧ ∃ i j k : Fin N, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∃ y : ℝ × ℝ,
        (y.1 - (c i).1) ^ 2 + (y.2 - (c i).2) ^ 2 = s ^ 2 ∧
        (y.1 - (c j).1) ^ 2 + (y.2 - (c j).2) ^ 2 = s ^ 2 ∧
        (y.1 - (c k).1) ^ 2 + (y.2 - (c k).2) ^ 2 = s ^ 2} =
    {s : ℝ | 0 < s ∧ ∃ i j : Fin N, i ≠ j ∧
        dist (prodToEuclidean (c i)) (prodToEuclidean (c j)) = 2 * s} ∪
      {s : ℝ | 0 < s ∧ ∃ i j k : Fin N, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        ∃ y : EuclideanSpace ℝ (Fin 2), dist y (prodToEuclidean (c i)) = s ∧
          dist y (prodToEuclidean (c j)) = s ∧ dist y (prodToEuclidean (c k)) = s} := by
  have hT : ∀ s : ℝ, 0 < s → ∀ i j : Fin N,
      (((c i).1 - (c j).1) ^ 2 + ((c i).2 - (c j).2) ^ 2 = (2 * s) ^ 2 ↔
        dist (prodToEuclidean (c i)) (prodToEuclidean (c j)) = 2 * s) := by
    intro s hs i j
    rw [← dist_prodToEuclidean_sq, sq_eq_sq₀ dist_nonneg (by positivity)]
  have hP : ∀ s : ℝ, 0 < s → ∀ (y : ℝ × ℝ) (m : Fin N),
      ((y.1 - (c m).1) ^ 2 + (y.2 - (c m).2) ^ 2 = s ^ 2 ↔
        dist (prodToEuclidean y) (prodToEuclidean (c m)) = s) := by
    intro s hs y m
    rw [← dist_prodToEuclidean_sq, sq_eq_sq₀ dist_nonneg hs.le]
  ext s
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  refine or_congr (and_congr_right fun hs => ?_) (and_congr_right fun hs => ?_)
  · simp only [hT s hs]
  · simp only [hP s hs]
    refine exists_congr fun i => exists_congr fun j => exists_congr fun k => ?_
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨_, hy⟩
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := prodToEuclidean_bijective.surjective y
      exact ⟨x, hy⟩

/-- **Finitely many event radii in coordinates.** For `N` distinct centres `c i` in `ℝ × ℝ`,
the radii `s > 0` at which two of the disks
`{p | (p.1 − (c i).1)² + (p.2 − (c i).2)² ≤ s²}` are tangent, or three of their boundary circles
about distinct indices pass through one point `y`, form a finite set with at most
`C(N, 2) + C(N, 3)` elements. This is `eventRadii_finite` transported by `eventRadii_prod_eq`;
injectivity of `c` is used (through `prodToEuclidean_bijective`) for the triple points. -/
theorem eventRadii_prod_finite {N : ℕ} (c : Fin N → ℝ × ℝ) (hc : Function.Injective c) :
    ({s : ℝ | 0 < s ∧ ∃ i j : Fin N, i ≠ j ∧
        ((c i).1 - (c j).1) ^ 2 + ((c i).2 - (c j).2) ^ 2 = (2 * s) ^ 2} ∪
      {s : ℝ | 0 < s ∧ ∃ i j k : Fin N, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∃ y : ℝ × ℝ,
        (y.1 - (c i).1) ^ 2 + (y.2 - (c i).2) ^ 2 = s ^ 2 ∧
        (y.1 - (c j).1) ^ 2 + (y.2 - (c j).2) ^ 2 = s ^ 2 ∧
        (y.1 - (c k).1) ^ 2 + (y.2 - (c k).2) ^ 2 = s ^ 2}).Finite ∧
    ({s : ℝ | 0 < s ∧ ∃ i j : Fin N, i ≠ j ∧
        ((c i).1 - (c j).1) ^ 2 + ((c i).2 - (c j).2) ^ 2 = (2 * s) ^ 2} ∪
      {s : ℝ | 0 < s ∧ ∃ i j k : Fin N, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∃ y : ℝ × ℝ,
        (y.1 - (c i).1) ^ 2 + (y.2 - (c i).2) ^ 2 = s ^ 2 ∧
        (y.1 - (c j).1) ^ 2 + (y.2 - (c j).2) ^ 2 = s ^ 2 ∧
        (y.1 - (c k).1) ^ 2 + (y.2 - (c k).2) ^ 2 = s ^ 2}).ncard ≤
      N.choose 2 + N.choose 3 := by
  rw [eventRadii_prod_eq]
  exact eventRadii_finite _ (prodToEuclidean_bijective.injective.comp hc)

/-- **The coordinate disk union is a union of Euclidean balls.** For `s ≥ 0` and any family of
centres `c i` in `ℝ × ℝ`, the set of pairs with `(p.1 − (c i).1)² + (p.2 − (c i).2)² < s²` for
some `i` (the set whose area `diskUnion_window` studies) is the preimage under
`prodToEuclidean` of the union of the open Euclidean balls of radius `s` about the images of
the centres. The hypothesis `s ≥ 0` is needed: for `s < 0` the coordinate condition still
holds at the centres, while the balls are empty. -/
theorem diskUnion_prod_eq_preimage {ι : Type*} (c : ι → ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    {p : ℝ × ℝ | ∃ i, (p.1 - (c i).1) ^ 2 + (p.2 - (c i).2) ^ 2 < s ^ 2} =
      prodToEuclidean ⁻¹' ⋃ i, Metric.ball (prodToEuclidean (c i)) s := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iUnion, Metric.mem_ball]
  refine exists_congr fun i => ?_
  rw [← dist_prodToEuclidean_sq, sq_lt_sq₀ dist_nonneg hs]

/-- **The area of the coordinate disk union.** For `s ≥ 0`, the Lebesgue measure on `ℝ × ℝ`
(the product of the Lebesgue measures on the factors) of the coordinate disk union equals the
Lebesgue measure of the union of the open Euclidean balls of radius `s` about the images of the
centres. This uses `diskUnion_prod_eq_preimage` and the fact that `prodToEuclidean` preserves
measure. -/
theorem volume_diskUnion_prod {ι : Type*} (c : ι → ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (volume : Measure (ℝ × ℝ))
        {p : ℝ × ℝ | ∃ i, (p.1 - (c i).1) ^ 2 + (p.2 - (c i).2) ^ 2 < s ^ 2} =
      volume (⋃ i, Metric.ball (prodToEuclidean (c i)) s) := by
  have hmp : MeasurePreserving prodToEuclidean volume volume := by
    have h := (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
    convert h using 1
    funext p
    simp [prodToEuclidean, MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinTwo]
  rw [diskUnion_prod_eq_preimage c hs]
  exact hmp.measure_preimage
    (isOpen_iUnion fun i => Metric.isOpen_ball).measurableSet.nullMeasurableSet

/-- **Event radii of an equilateral triangle of centres.** For the centres `(0, 0)`, `(2, 0)`,
`(1, √3)`, which are pairwise at distance `2`, the event radii are exactly `1`, where the three
disks touch in pairs, and the circumradius `2 / √3`, where the three boundary circles pass
through the centre `(1, 1 / √3)` of the triangle. The upper bound `2 / √3` for the triple-point
radii comes from `triplePoint_radius_subsingleton`: three distinct points of the plane have at
most one common equidistance value. -/
theorem equilateral_eventRadii (c : Fin 3 → ℝ × ℝ)
    (hc : c = ![(0, 0), (2, 0), (1, Real.sqrt 3)]) :
    {s : ℝ | 0 < s ∧ ∃ i j : Fin 3, i ≠ j ∧
        ((c i).1 - (c j).1) ^ 2 + ((c i).2 - (c j).2) ^ 2 = (2 * s) ^ 2} ∪
      {s : ℝ | 0 < s ∧ ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∃ y : ℝ × ℝ,
        (y.1 - (c i).1) ^ 2 + (y.2 - (c i).2) ^ 2 = s ^ 2 ∧
        (y.1 - (c j).1) ^ 2 + (y.2 - (c j).2) ^ 2 = s ^ 2 ∧
        (y.1 - (c k).1) ^ 2 + (y.2 - (c k).2) ^ 2 = s ^ 2} =
    {1, 2 / Real.sqrt 3} := by
  subst hc
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hT : {s : ℝ | 0 < s ∧ ∃ i j : Fin 3, i ≠ j ∧
      ((![((0 : ℝ), (0 : ℝ)), (2, 0), (1, Real.sqrt 3)] i).1 -
          (![((0 : ℝ), (0 : ℝ)), (2, 0), (1, Real.sqrt 3)] j).1) ^ 2 +
        ((![((0 : ℝ), (0 : ℝ)), (2, 0), (1, Real.sqrt 3)] i).2 -
          (![((0 : ℝ), (0 : ℝ)), (2, 0), (1, Real.sqrt 3)] j).2) ^ 2 = (2 * s) ^ 2} = {1} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hs, i, j, hij, h⟩
      have h4 : (2 * s) ^ 2 = 4 := by
        rw [← h]
        fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> nlinarith
      have : (s - 1) * (s + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h <;> linarith
    · rintro rfl
      exact ⟨one_pos, 0, 1, by decide, by norm_num⟩
  set c : Fin 3 → ℝ × ℝ := ![(0, 0), (2, 0), (1, Real.sqrt 3)] with hc
  -- the centre `y₀ = (1, 1 / √3)` is at distance `2 / √3` from the three centres
  have hy₀ : ∀ m : Fin 3, dist (prodToEuclidean (1, 1 / Real.sqrt 3)) (prodToEuclidean (c m)) =
      2 / Real.sqrt 3 := by
    intro m
    rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_prodToEuclidean_sq]
    fin_cases m <;> simp [hc] <;> field_simp <;> nlinarith
  have hne : ∀ m n : Fin 3, m ≠ n → prodToEuclidean (c m) ≠ prodToEuclidean (c n) := by
    intro m n hmn
    refine prodToEuclidean_bijective.injective.ne ?_
    fin_cases m <;> fin_cases n <;> simp [hc, Prod.ext_iff] at hmn ⊢
  have hP : {s : ℝ | 0 < s ∧ ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∃ y : ℝ × ℝ,
      (y.1 - (c i).1) ^ 2 + (y.2 - (c i).2) ^ 2 = s ^ 2 ∧
      (y.1 - (c j).1) ^ 2 + (y.2 - (c j).2) ^ 2 = s ^ 2 ∧
      (y.1 - (c k).1) ^ 2 + (y.2 - (c k).2) ^ 2 = s ^ 2} = {2 / Real.sqrt 3} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hs, i, j, k, hij, hik, hjk, y, hi, hj, hk⟩
      -- three pairwise distinct indices of `Fin 3` exhaust it
      have hall : ∀ m : Fin 3, m = i ∨ m = j ∨ m = k := by
        intro m
        simp only [ne_eq, Fin.ext_iff] at hij hik hjk ⊢
        have := i.isLt; have := j.isLt; have := k.isLt; have := m.isLt
        omega
      have hd : ∀ m : Fin 3, dist (prodToEuclidean y) (prodToEuclidean (c m)) = s := by
        intro m
        rw [← sq_eq_sq₀ dist_nonneg hs.le, dist_prodToEuclidean_sq]
        rcases hall m with rfl | rfl | rfl <;> assumption
      exact triplePoint_radius_subsingleton _ _ _ (hne 0 1 (by decide)) (hne 0 2 (by decide))
        (hne 1 2 (by decide)) ⟨_, hd 0, hd 1, hd 2⟩ ⟨_, hy₀ 0, hy₀ 1, hy₀ 2⟩
    · rintro rfl
      refine ⟨by positivity, 0, 1, 2, by decide, by decide, by decide, (1, 1 / Real.sqrt 3), ?_⟩
      have hq : ∀ m : Fin 3,
          (1 - (c m).1) ^ 2 + (1 / Real.sqrt 3 - (c m).2) ^ 2 = (2 / Real.sqrt 3) ^ 2 := by
        intro m
        rw [← hy₀ m, dist_prodToEuclidean_sq]
      exact ⟨hq 0, hq 1, hq 2⟩
  rw [hT, hP, Set.singleton_union]

end RicciFlow.Geometry.Surface
