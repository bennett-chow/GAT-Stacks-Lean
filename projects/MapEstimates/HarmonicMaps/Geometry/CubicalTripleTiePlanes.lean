/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.Max

/-!
# Finite codimension-two planes containing actual triple-coordinate ties
-/

noncomputable section

open Set Module

namespace EuclideanSpace

/-- The pair of actual coordinate differences defining a signed triple tie. -/
private def coordinateDifferencePair {m : ℕ} (i j k : Fin m) (σ τ : ℝ) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ × ℝ :=
  LinearMap.prod
    ((EuclideanSpace.proj i).toLinearMap - σ • (EuclideanSpace.proj j).toLinearMap :
      EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ)
    ((EuclideanSpace.proj i).toLinearMap - τ • (EuclideanSpace.proj k).toLinearMap :
      EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ)

@[simp]
private theorem coordinateDifferencePair_apply {m : ℕ} (i j k : Fin m) (σ τ : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    coordinateDifferencePair i j k σ τ x = (x i - σ * x j, x i - τ * x k) := rfl

/-- Distinct coordinate indices and nonzero coefficients give two independent
normal equations, witnessed by an explicit right preimage. -/
private theorem coordinateDifferencePair_surjective {m : ℕ} {i j k : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {σ τ : ℝ} (hσ : σ ≠ 0) (hτ : τ ≠ 0) :
    Function.Surjective (coordinateDifferencePair i j k σ τ) := by
  intro z
  refine ⟨EuclideanSpace.single j (-(z.1 / σ)) +
    EuclideanSpace.single k (-(z.2 / τ)), ?_⟩
  rw [coordinateDifferencePair_apply]
  simp only [PiLp.add_apply, PiLp.single_apply, hij, hik, hjk, hjk.symm,
    ite_false, ite_true, zero_add, add_zero]
  apply Prod.ext
  · change 0 - σ * (-(z.1 / σ)) = z.1
    calc
      0 - σ * (-(z.1 / σ)) = σ * (z.1 / σ) := by ring
      _ = z.1 := mul_div_cancel₀ z.1 hσ
  · change 0 - τ * (-(z.2 / τ)) = z.2
    calc
      0 - τ * (-(z.2 / τ)) = τ * (z.2 / τ) := by ring
      _ = z.2 := mul_div_cancel₀ z.2 hτ

/-- The kernel of these actual two normal equations has codimension two. -/
private theorem finrank_ker_coordinateDifferencePair {d : ℕ}
    {i j k : Fin (d + 3)} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {σ τ : ℝ} (hσ : σ ≠ 0) (hτ : τ ≠ 0) :
    finrank ℝ (coordinateDifferencePair i j k σ τ).ker = d + 1 := by
  have hs := coordinateDifferencePair_surjective hij hik hjk hσ hτ
  have hd := (coordinateDifferencePair i j k σ τ).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at hd
  simp only [finrank_prod, finrank_self, finrank_euclideanSpace_fin] at hd
  omega

/-- Finite signed triples of distinct coordinate indices. -/
abbrev SignedCoordinateTriple (d : ℕ) :=
  {q : (Fin (d + 3) × Fin (d + 3) × Fin (d + 3)) × (Bool × Bool) //
    q.1.1 ≠ q.1.2.1 ∧ q.1.1 ≠ q.1.2.2 ∧ q.1.2.1 ≠ q.1.2.2}

private def tripleUnitSign (b : Bool) : ℝ := if b then 1 else -1

private theorem tripleUnitSign_ne_zero (b : Bool) : tripleUnitSign b ≠ 0 := by
  cases b <;> norm_num [tripleUnitSign]

/-- The actual linear affine plane for one signed triple. -/
def cubicalTripleTiePlane {d : ℕ} (q : SignedCoordinateTriple d) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 3))) :=
  (coordinateDifferencePair q.1.1.1 q.1.1.2.1 q.1.1.2.2
    (tripleUnitSign q.1.2.1) (tripleUnitSign q.1.2.2)).ker.toAffineSubspace

/-- Every plane in the finite family is a genuine nonempty plane. -/
theorem cubicalTripleTiePlane_nonempty {d : ℕ} (q : SignedCoordinateTriple d) :
    (cubicalTripleTiePlane q : Set (EuclideanSpace ℝ (Fin (d + 3)))).Nonempty :=
  ⟨0, (coordinateDifferencePair q.1.1.1 q.1.1.2.1 q.1.1.2.2
    (tripleUnitSign q.1.2.1) (tripleUnitSign q.1.2.2)).ker.zero_mem⟩

/-- The affine family has exactly the rank needed for codimension-two removal. -/
theorem cubicalTripleTiePlane_dimension {d : ℕ} (q : SignedCoordinateTriple d) :
    finrank ℝ (cubicalTripleTiePlane q).direction = d + 1 := by
  rw [cubicalTripleTiePlane, Submodule.toAffineSubspace_direction]
  exact finrank_ker_coordinateDifferencePair q.2.1 q.2.2.1 q.2.2.2
    (tripleUnitSign_ne_zero _) (tripleUnitSign_ne_zero _)

private theorem exists_tripleUnitSign {a b : ℝ} (h : |a| = |b|) :
    ∃ σ : Bool, a = tripleUnitSign σ * b := by
  rcases abs_eq_abs.mp h with h | h
  · exact ⟨true, by simpa [tripleUnitSign] using h⟩
  · exact ⟨false, by simpa [tripleUnitSign] using h⟩

/-- Three equal absolute coordinate values lie in one of the actual planes.
Maximality is not needed, so this also covers every triple maximal tie. -/
theorem mem_iUnion_cubicalTripleTiePlane_of_three_abs_eq {d : ℕ}
    (x : EuclideanSpace ℝ (Fin (d + 3))) {i j k : Fin (d + 3)}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hijabs : |x i| = |x j|) (hikabs : |x i| = |x k|) :
    x ∈ ⋃ q : SignedCoordinateTriple d, (cubicalTripleTiePlane q : Set _) := by
  obtain ⟨σ, hσ⟩ := exists_tripleUnitSign hijabs
  obtain ⟨τ, hτ⟩ := exists_tripleUnitSign hikabs
  let q : SignedCoordinateTriple d := ⟨((i, j, k), (σ, τ)), hij, hik, hjk⟩
  refine mem_iUnion.mpr ⟨q, ?_⟩
  change coordinateDifferencePair i j k (tripleUnitSign σ) (tripleUnitSign τ) x = 0
  rw [coordinateDifferencePair_apply]
  exact Prod.ext (sub_eq_zero.mpr hσ) (sub_eq_zero.mpr hτ)

/-- The vertex is included in the finite exceptional union in every dimension
at least three. -/
theorem zero_mem_iUnion_cubicalTripleTiePlane (d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin (d + 3))) ∈
      ⋃ q : SignedCoordinateTriple d, (cubicalTripleTiePlane q : Set _) := by
  let i : Fin (d + 3) := ⟨0, by omega⟩
  let j : Fin (d + 3) := ⟨1, by omega⟩
  let k : Fin (d + 3) := ⟨2, by omega⟩
  apply mem_iUnion_cubicalTripleTiePlane_of_three_abs_eq (i := i) (j := j) (k := k)
  · simp [i, j]
  · simp [i, k]
  · simp [j, k]
  · rfl
  · rfl

/-- The vertex and all triple maximal-coordinate ties are covered by this
finite family of nonempty codimension-two affine planes. The family may also
contain nonmaximal triple ties. -/
theorem triple_maximal_ties_subset_iUnion_cubicalTripleTiePlane (d : ℕ) :
    {x : EuclideanSpace ℝ (Fin (d + 3)) | x = 0 ∨
      ∃ i j k : Fin (d + 3), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        |x i| = ‖x.ofLp‖ ∧ |x j| = ‖x.ofLp‖ ∧ |x k| = ‖x.ofLp‖} ⊆
      ⋃ q : SignedCoordinateTriple d, (cubicalTripleTiePlane q : Set _) := by
  intro x hx
  rcases hx with rfl | ⟨i, j, k, hij, hik, hjk, hi, hj, hk⟩
  · exact zero_mem_iUnion_cubicalTripleTiePlane d
  · exact mem_iUnion_cubicalTripleTiePlane_of_three_abs_eq x hij hik hjk
      (hi.trans hj.symm) (hi.trans hk.symm)

private theorem exists_abs_coordinate_eq_supNorm {m : ℕ} [NeZero m]
    (x : EuclideanSpace ℝ (Fin m)) : ∃ i, |x i| = ‖x.ofLp‖ := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun j => |x j|)
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin m)).Nonempty)
  refine ⟨i, le_antisymm ?_ ?_⟩
  · simpa only [Real.norm_eq_abs] using norm_le_pi_norm x.ofLp i
  · apply (pi_norm_le_iff_of_nonneg (abs_nonneg (x i))).mpr
    intro j
    simpa only [Real.norm_eq_abs] using hi j (Finset.mem_univ j)

private theorem exists_unique_unit_sign {a r : ℝ} (hr : 0 < r) (ha : |a| = r) :
    ∃! σ : ℝ, |σ| = 1 ∧ σ * a = r := by
  have ha0 : a ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at ha
    exact hr.ne' ha.symm
  have hs : ∃ σ : ℝ, |σ| = 1 ∧ σ * a = r := by
    by_cases h : 0 ≤ a
    · refine ⟨1, by norm_num, ?_⟩
      simpa only [one_mul, abs_of_nonneg h] using ha
    · refine ⟨-1, by norm_num, ?_⟩
      simpa only [neg_one_mul, abs_of_neg (lt_of_not_ge h)] using ha
  obtain ⟨σ, hσ⟩ := hs
  refine ⟨σ, hσ, fun τ hτ => ?_⟩
  exact mul_right_cancel₀ ha0 (hτ.2.trans hσ.2.symm)

/-- Off the finite exceptional union the maximal cube coordinate is either
unique or attained at exactly two distinct coordinates. All other coordinates
are strictly smaller, and each active coordinate has a unique unit sign.
This is an actual geometric classification, with no face-cover premise. -/
theorem one_or_two_maximal_coordinates_off_cubicalTripleTiePlanes {d : ℕ}
    (x : EuclideanSpace ℝ (Fin (d + 3)))
    (hx : x ∉ ⋃ q : SignedCoordinateTriple d, (cubicalTripleTiePlane q : Set _)) :
    x ≠ 0 ∧
    (∀ i, |x i| = ‖x.ofLp‖ → ∃! σ : ℝ, |σ| = 1 ∧ σ * x i = ‖x.ofLp‖) ∧
    ((∃ i, |x i| = ‖x.ofLp‖ ∧ ∀ j, j ≠ i → |x j| < ‖x.ofLp‖) ∨
      ∃ i j, i ≠ j ∧ |x i| = ‖x.ofLp‖ ∧ |x j| = ‖x.ofLp‖ ∧
        ∀ k, k ≠ i → k ≠ j → |x k| < ‖x.ofLp‖) := by
  have hx0 : x ≠ 0 := by
    intro hzero
    subst x
    exact hx (zero_mem_iUnion_cubicalTripleTiePlane d)
  have hnorm : 0 < ‖x.ofLp‖ :=
    norm_pos_iff.mpr fun h => hx0 ((WithLp.ofLp_injective 2) h)
  refine ⟨hx0, fun i hi => exists_unique_unit_sign hnorm hi, ?_⟩
  obtain ⟨i, hi⟩ := exists_abs_coordinate_eq_supNorm x
  have hle (j : Fin (d + 3)) : |x j| ≤ ‖x.ofLp‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm x.ofLp j
  by_cases hsecond : ∃ j, j ≠ i ∧ |x j| = ‖x.ofLp‖
  · obtain ⟨j, hji, hj⟩ := hsecond
    right
    refine ⟨i, j, hji.symm, hi, hj, fun k hki hkj => ?_⟩
    by_contra hk
    have hkeq : |x k| = ‖x.ofLp‖ := le_antisymm (hle k) (le_of_not_gt hk)
    exact hx (mem_iUnion_cubicalTripleTiePlane_of_three_abs_eq x hji.symm hki.symm
      hkj.symm (hi.trans hj.symm) (hi.trans hkeq.symm))
  · left
    refine ⟨i, hi, fun j hji => ?_⟩
    by_contra hj
    exact hsecond ⟨j, hji, le_antisymm (hle j) (le_of_not_gt hj)⟩

end EuclideanSpace
end
