/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Fin.SuccPred

/-! # Enough unit vectors give an orthonormal integral basis

Let `M` be an `n × n` symmetric integer matrix and let `B(x, y) = xᵀ M y` be the integral
bilinear form on the lattice `ℤⁿ` with Gram matrix `M`. Assume `B` is *positive definite on the
lattice*: `B(x, x) > 0` for every nonzero `x ∈ ℤⁿ`. (For an integer matrix this is equivalent to
positive definiteness of `M` as a real matrix; the implication used by consumers is
`pos_of_posDef_map`.) A *unit vector* is a lattice vector `v` with `B(v, v) = 1`.

This file proves:

* (a) two unit vectors `u, v` with `v ≠ ±u` are orthogonal: `B(u, v) = 0`
  (`unit_vectors_orthogonal`). Indeed `B(u ∓ v, u ∓ v) = 2 ∓ 2 B(u, v)` is a positive integer,
  so the integer `B(u, v)` lies strictly between `-1` and `1`;
* (b) if the lattice contains at least `2n` unit vectors, then `n` of them form a `ℤ`-basis
  `e₁, …, eₙ` of `ℤⁿ` with `B(eᵢ, eⱼ) = δᵢⱼ` (`exists_orthonormal_basis`). The unit vectors come
  in pairs `±v`; at least `n` pairs occur, and one vector from each of `n` distinct pairs gives
  `n` pairwise orthogonal unit vectors by (a). If `E` is the matrix with these columns, then
  `Eᵀ M E = 1`, so `E` has a left inverse over `ℤ`, `det E = ±1`, and the columns are a basis;
* (c) Donaldson's last step: a definite form that is diagonal in an integral basis and has
  `det M = ±1` is `±I` (`eq_one_or_eq_neg_one_of_isDiag`). Each diagonal entry divides the
  determinant, hence is `±1`, and definiteness fixes the sign.

Unimodularity is not assumed in (a) and (b); in (b) it is a consequence (`det M = 1`).

Source: Differential Geometry Stacks Project, gauge theory, `gauge-theory/donaldson/elkies.html`
(sections "proof" and "series", where the standard lattice has exactly `2n` unit vectors) and
`gauge-theory/donaldson/` (sections "theorem" and "sheared", the last step of Donaldson's
diagonalization theorem).
-/

open Matrix

namespace RicciFlow.Gauge.UnitVectorsBasis

/-- Bridge from real positive definiteness. If the integer matrix `M`, viewed as a real matrix,
is positive definite (`Matrix.PosDef`), then `B(x, x) = xᵀ M x > 0` for every nonzero integer
vector `x`: the integer `B(x, x)` casts to the real quadratic form at the real vector `x`. -/
theorem pos_of_posDef_map {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hM : (M.map (Int.cast : ℤ → ℝ)).PosDef) (x : Fin n → ℤ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ M *ᵥ x := by
  have hx' : (fun i => (x i : ℝ)) ≠ 0 := by
    intro h
    apply hx
    funext i
    have hi : (x i : ℝ) = 0 := by simpa using congr_fun h i
    simpa using hi
  have h := hM.dotProduct_mulVec_pos hx'
  have hcast : star (fun i => (x i : ℝ)) ⬝ᵥ (M.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i => (x i : ℝ)) =
      ((x ⬝ᵥ M *ᵥ x : ℤ) : ℝ) := by
    simp [dotProduct, mulVec]
  rw [hcast] at h
  exact_mod_cast h

/-- (a) Distinct unit vectors are orthogonal unless they are opposite. Let `M` be symmetric
(`hM`, used to identify `B(v, u)` with `B(u, v)`) with `B(x, x) > 0` for `x ≠ 0` (`hpos`).
If `B(u, u) = B(v, v) = 1`, `v ≠ u` and `v ≠ -u`, then `B(u, v) = 0`. Positivity applied to
`u - v ≠ 0` gives `2 - 2 B(u, v) > 0`, and applied to `u + v ≠ 0` gives `2 + 2 B(u, v) > 0`. -/
theorem unit_vectors_orthogonal {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (hM : M.IsSymm)
    (hpos : ∀ x : Fin n → ℤ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x)
    (u v : Fin n → ℤ) (hu : u ⬝ᵥ M *ᵥ u = 1) (hv : v ⬝ᵥ M *ᵥ v = 1) (hvu : v ≠ u)
    (hvu' : v ≠ -u) : u ⬝ᵥ M *ᵥ v = 0 := by
  have hsym : v ⬝ᵥ M *ᵥ u = u ⬝ᵥ M *ᵥ v := hM.dotProduct_mulVec_comm
  have h1 : 0 < (u - v) ⬝ᵥ M *ᵥ (u - v) := hpos _ (sub_ne_zero.mpr (Ne.symm hvu))
  have h2 : 0 < (u + v) ⬝ᵥ M *ᵥ (u + v) := by
    refine hpos _ fun h => hvu' ?_
    rw [← sub_eq_zero, sub_neg_eq_add, add_comm]
    exact h
  have e1 : (u - v) ⬝ᵥ M *ᵥ (u - v) = 2 - 2 * (u ⬝ᵥ M *ᵥ v) := by
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub]
    rw [hu, hv, hsym]
    ring
  have e2 : (u + v) ⬝ᵥ M *ᵥ (u + v) = 2 + 2 * (u ⬝ᵥ M *ᵥ v) := by
    simp only [mulVec_add, add_dotProduct, dotProduct_add]
    rw [hu, hv, hsym]
    ring
  omega

/-- A fiber of the pairing map `v ↦ {v, -v}` has at most two elements: every `a` with
`{a, -a} = b` lies in `b`, and `b = {a₀, -a₀}` has at most two elements once one such `a₀`
exists. -/
theorem card_filter_pair_le_two {n : ℕ} (s : Finset (Fin n → ℤ)) (b : Finset (Fin n → ℤ)) :
    (s.filter fun a => ({a, -a} : Finset (Fin n → ℤ)) = b).card ≤ 2 := by
  classical
  rcases (s.filter fun a => ({a, -a} : Finset (Fin n → ℤ)) = b).eq_empty_or_nonempty with h | h
  · simp [h]
  · obtain ⟨a₀, ha₀⟩ := h
    have hb : b = {a₀, -a₀} := ((Finset.mem_filter.mp ha₀).2).symm
    calc (s.filter fun a => ({a, -a} : Finset (Fin n → ℤ)) = b).card
        ≤ b.card := by
          refine Finset.card_le_card fun a ha => ?_
          rw [← (Finset.mem_filter.mp ha).2]
          simp
      _ ≤ 2 := hb ▸ Finset.card_le_two

/-- From at least `2n` unit vectors one can select `n` pairwise orthogonal ones. Here
`s` is a finite set of lattice vectors with `B(v, v) = 1` (`hunit`) and `2n ≤ #s` (`hs`).
The map `v ↦ {v, -v}` has fibers of size at most two, so at least `n` pairs occur; one vector
from each of `n` distinct pairs gives `eᵢ ∈ s` with `B(eᵢ, eⱼ) = δᵢⱼ`, using (a) for `i ≠ j`
(this is where symmetry `hM` and positivity `hpos` are used). -/
theorem exists_orthonormal_family {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (hM : M.IsSymm)
    (hpos : ∀ x : Fin n → ℤ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x)
    (s : Finset (Fin n → ℤ)) (hs : 2 * n ≤ s.card) (hunit : ∀ v ∈ s, v ⬝ᵥ M *ᵥ v = 1) :
    ∃ e : Fin n → Fin n → ℤ, (∀ i, e i ∈ s) ∧
      ∀ i j, e i ⬝ᵥ M *ᵥ e j = if i = j then 1 else 0 := by
  classical
  set f : (Fin n → ℤ) → Finset (Fin n → ℤ) := fun v => {v, -v} with hf
  set t := s.image f with ht
  have hst : s.card ≤ 2 * t.card :=
    Finset.card_le_mul_card_image s 2 fun b _ => card_filter_pair_le_two s b
  have hnt : n ≤ t.card := by omega
  let g : Fin n → t := fun i => t.equivFin.symm (Fin.castLE hnt i)
  have hg : Function.Injective g := t.equivFin.symm.injective.comp (Fin.castLE_injective hnt)
  have hrep : ∀ i, ∃ v ∈ s, f v = (g i : Finset (Fin n → ℤ)) :=
    fun i => Finset.mem_image.mp (g i).2
  choose e hes hef using hrep
  refine ⟨e, hes, fun i j => ?_⟩
  split_ifs with hij
  · subst hij
    exact hunit _ (hes i)
  · have hne : f (e i) ≠ f (e j) := by
      rw [hef, hef]
      exact fun h => hij (hg (Subtype.ext h))
    refine unit_vectors_orthogonal M hM hpos _ _ (hunit _ (hes i)) (hunit _ (hes j)) ?_ ?_
    · intro h
      exact hne (by rw [h])
    · intro h
      apply hne
      rw [h, hf]
      simp [Finset.pair_comm]

/-- An orthonormal family of `n` lattice vectors is a `ℤ`-basis. If `e₁, …, eₙ ∈ ℤⁿ` satisfy
`B(eᵢ, eⱼ) = δᵢⱼ` (`he`), then the matrix `E` with columns `eⱼ` satisfies `(Eᵀ M) E = 1`, so
`det E` is a unit of `ℤ`; the determinant criterion `Module.Basis.is_basis_iff_det` then says
the `eᵢ` are linearly independent and span `ℤⁿ`. No positivity or symmetry is needed here. -/
theorem isUnit_det_of_orthonormal {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (e : Fin n → Fin n → ℤ) (he : ∀ i j, e i ⬝ᵥ M *ᵥ e j = if i = j then 1 else 0) :
    IsUnit ((Pi.basisFun ℤ (Fin n)).det e) := by
  rw [Module.Basis.det_apply]
  refine Matrix.isUnit_det_of_left_inverse (B := Matrix.of e * M) ?_
  ext i j
  rw [one_apply, ← he i j]
  simp only [Matrix.mul_apply, of_apply, Module.Basis.toMatrix_apply, Pi.basisFun_repr,
    Finset.sum_mul, mul_assoc, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_comm

/-- (b) Enough unit vectors give an orthonormal integral basis. Let `M` be symmetric (`hM`)
with `B(x, x) > 0` for `x ≠ 0` (`hpos`), and let `s` be a finite set of at least `2n`
(`hs`) lattice vectors of square one (`hunit`). Then some `n` vectors of `s` form a `ℤ`-basis
`e` of `ℤⁿ` with `B(eᵢ, eⱼ) = δᵢⱼ`; in this basis the form is the standard form `I`. -/
theorem exists_orthonormal_basis {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (hM : M.IsSymm)
    (hpos : ∀ x : Fin n → ℤ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x)
    (s : Finset (Fin n → ℤ)) (hs : 2 * n ≤ s.card) (hunit : ∀ v ∈ s, v ⬝ᵥ M *ᵥ v = 1) :
    ∃ e : Module.Basis (Fin n) ℤ (Fin n → ℤ),
      (∀ i, e i ∈ s) ∧ ∀ i j, e i ⬝ᵥ M *ᵥ e j = if i = j then 1 else 0 := by
  obtain ⟨e, hes, he⟩ := exists_orthonormal_family M hM hpos s hs hunit
  obtain ⟨hli, hsp⟩ :=
    (Module.Basis.is_basis_iff_det (Pi.basisFun ℤ (Fin n))).mpr (isUnit_det_of_orthonormal M e he)
  refine ⟨Module.Basis.mk hli hsp.ge, fun i => ?_, fun i j => ?_⟩
  · rw [Module.Basis.mk_apply]
    exact hes i
  · rw [Module.Basis.mk_apply, Module.Basis.mk_apply]
    exact he i j

/-- A positive definite diagonal integer matrix with unit determinant is the identity. The
diagonal entry `Mᵢᵢ = B(eᵢ, eᵢ)` is positive by `hpos`; it divides `det M = ∏ᵢ Mᵢᵢ` (diagonal by
`hD`), which is a unit by `hdet`, so `Mᵢᵢ = 1`. -/
theorem eq_one_of_isDiag_of_pos {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (hD : M.IsDiag)
    (hpos : ∀ x : Fin n → ℤ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x) (hdet : IsUnit M.det) : M = 1 := by
  have hdiag : M = diagonal fun i => M i i := by
    ext i j
    by_cases h : i = j
    · subst h
      simp
    · simp [diagonal_apply_ne _ h, hD h]
  have hii : ∀ i, 0 < M i i := by
    intro i
    have hne : (Pi.single i 1 : Fin n → ℤ) ≠ 0 := fun h => by simpa using congr_fun h i
    simpa using hpos _ hne
  have hdet' : M.det = ∏ i, M i i := by
    have : M.det = (diagonal fun i => M i i).det := by rw [← hdiag]
    rw [this, det_diagonal]
  have hone : ∀ i, M i i = 1 := by
    intro i
    have hdvd : M i i ∣ M.det := hdet' ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_unit hdvd hdet) with h | h
    · exact h
    · linarith [hii i]
  ext i j
  by_cases h : i = j
  · subst h
    simp [hone]
  · simp [hD h, one_apply_ne h]

/-- (c) Donaldson's last step. Let `M` be the Gram matrix of a form in an integral basis in
which it is diagonal (`hD`). If the form is definite, positive or negative (`hdef`), and
unimodular, `det M = ±1` (`hdet`), then `M = I` or `M = -I`. The negative case is the positive
case applied to `-M`, whose determinant `(-1)ⁿ det M` is again a unit. -/
theorem eq_one_or_eq_neg_one_of_isDiag {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (hD : M.IsDiag)
    (hdef : (∀ x : Fin n → ℤ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x) ∨
      (∀ x : Fin n → ℤ, x ≠ 0 → x ⬝ᵥ M *ᵥ x < 0))
    (hdet : IsUnit M.det) : M = 1 ∨ M = -1 := by
  rcases hdef with hpos | hneg
  · exact Or.inl (eq_one_of_isDiag_of_pos M hD hpos hdet)
  · refine Or.inr ?_
    have hpos' : ∀ x : Fin n → ℤ, x ≠ 0 → 0 < x ⬝ᵥ (-M) *ᵥ x := by
      intro x hx
      simpa [neg_mulVec, dotProduct_neg] using hneg x hx
    have hdet' : IsUnit (-M).det := by
      rw [det_neg]
      exact (isUnit_neg_one.pow _).mul hdet
    rw [← neg_neg M, eq_one_of_isDiag_of_pos (-M) hD.neg hpos' hdet']

end RicciFlow.Gauge.UnitVectorsBasis
