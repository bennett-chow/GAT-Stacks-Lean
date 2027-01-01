/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Module

/-! # Perfect integral pairings and unimodular matrices

This file checks the algebra in the Stacks page "Why the integral pairing is perfect"
(`gauge-theory/donaldson/duality.html`, sections `#lattice-dual`, `#statement`, `#evaluation`,
`#loops` and `#triangle`).

Fix a lattice `ℤⁿ` and an integer `n × n` matrix `M`. Write `Q(x, y) = x ⬝ᵥ (M *ᵥ y)` for the
bilinear pairing with Gram matrix `M`, so `Q(eᵢ, eⱼ) = M i j` on the standard basis. The pairing
is *perfect* if every `ℤ`-linear functional `φ : ℤⁿ → ℤ` equals `Q(-, y)` for exactly one `y`.

What is proved here.

* `perfect_pairing_iff_isUnit_det`: `Q` is perfect if and only if `det M` is a unit of `ℤ`.
  `bijective_mulVec_iff_isUnit_det` and `bijective_mulVec_iff_det_eq_one_or_neg_one` give the
  matrix form: `y ↦ M y` is a bijection of `ℤⁿ` iff `det M = 1` or `det M = -1`.
  `pairing_single_single` identifies the Gram entries `Q(eᵢ, eⱼ) = M i j`.
* `det_mul_det_eq_one` and `det_eq_one_or_neg_one_of_mul_eq_one`: an integral right inverse `N`
  forces `det M * det N = 1`, hence `det M = ±1`. `mul_det_smul_adjugate`: conversely, if
  `det M = ±1` then `det M • adj M`, that is `det M` times the transpose of the cofactor matrix,
  is a two-sided integral inverse (here `1 / det M = det M`).
  `map_mul_map_eq_one_zmod_two`: reduction modulo two keeps `M * N = 1`.
* The examples of the page: `not_exists_two_mul_eq_self` (the pairing `B(x, y) = 2xy` on `ℤ`
  misses the functional `x ↦ x`) and `half_not_extend_double_extends` (the map `2m ↦ m` on `2ℤ`
  has no extension to a homomorphism `ℤ → ℤ`, while twice that map extends).
* `eval_eq_zero_of_torsion`: an integer-valued homomorphism kills every torsion element.
* `sum_smul_sub_eq_zero_of_cycle`: the vertex cancellation in the loop argument of `#loops`.
* `triangle_cap_sign`: the sign check of the cap boundary formula on a triangle (`#triangle`).

Not proved here: Poincaré duality, the cap and cup identity, the universal coefficient argument,
and the identification of the intersection lattice with a unimodular Gram matrix. This file only
checks the finite algebra the page uses at those steps.
-/

namespace RicciFlow.Gauge.LatticeDualUnimodular

open Matrix

/-- **Bijective on the lattice iff unimodular.** For an integer square matrix `M`, the map
`y ↦ M *ᵥ y` is a bijection of `ℤⁿ` exactly when `det M` is a unit of `ℤ`. Surjectivity alone
already gives an integral right inverse (`Matrix.mulVec_surjective_iff_isUnit`). Injectivity alone
is not enough over `ℤ`: the `1 × 1` matrix `(2)` is injective with determinant `2` (not proved in
this file; checked in `checks/LatticeDualUnimodularChecks.lean`). -/
theorem bijective_mulVec_iff_isUnit_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    Function.Bijective M.mulVec ↔ IsUnit M.det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  refine ⟨fun h => Matrix.mulVec_surjective_iff_isUnit.mp h.2, fun h => ?_⟩
  exact ⟨Matrix.mulVec_injective_of_isUnit h, Matrix.mulVec_surjective_iff_isUnit.mpr h⟩

/-- **Unimodular means determinant `±1`.** The map `y ↦ M *ᵥ y` is a bijection of `ℤⁿ` exactly
when `det M = 1` or `det M = -1`, since these are the units of `ℤ` (`Int.isUnit_iff`). -/
theorem bijective_mulVec_iff_det_eq_one_or_neg_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    Function.Bijective M.mulVec ↔ M.det = 1 ∨ M.det = -1 := by
  rw [bijective_mulVec_iff_isUnit_det, Int.isUnit_iff]

/-- **Gram entries.** With `Q(x, y) = x ⬝ᵥ (M *ᵥ y)` and `eᵢ = Pi.single i 1` the standard basis
vector, `Q(eᵢ, eⱼ) = M i j`. So the `j`-th column of the map `y ↦ Q(-, y)`, written in the dual
basis, has entries `Q(eᵢ, eⱼ)`: its matrix is the Gram matrix `M`. -/
theorem pairing_single_single {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    (Pi.single i 1 : Fin n → ℤ) ⬝ᵥ (M *ᵥ (Pi.single j 1 : Fin n → ℤ)) = M i j := by
  rw [single_dotProduct, one_mul, mulVec_single_one, col_apply]

/-- The functional `x ↦ x ⬝ᵥ w` on `ℤⁿ`, as a `ℤ`-linear map. -/
private def dotLin {n : ℕ} (w : Fin n → ℤ) : (Fin n → ℤ) →ₗ[ℤ] ℤ where
  toFun x := x ⬝ᵥ w
  map_add' a b := add_dotProduct a b w
  map_smul' c x := smul_dotProduct c x w

/-- Every `ℤ`-linear functional on `ℤⁿ` is the dot product with the vector of its values on the
standard basis. -/
private lemma eq_dotProduct {n : ℕ} (φ : (Fin n → ℤ) →ₗ[ℤ] ℤ) (x : Fin n → ℤ) :
    φ x = x ⬝ᵥ fun i => φ (fun j => if i = j then 1 else 0) := by
  rw [LinearMap.pi_apply_eq_sum_univ φ x]
  simp only [dotProduct, smul_eq_mul]

/-- Two vectors with the same dot product against every vector are equal (test on `eᵢ`). -/
private lemma eq_of_dotProduct_eq {n : ℕ} {a b : Fin n → ℤ} (h : ∀ x, x ⬝ᵥ a = x ⬝ᵥ b) :
    a = b := by
  funext i
  simpa only [single_dotProduct, one_mul] using h (Pi.single i 1)

/-- **Perfect pairing iff unimodular.** Let `Q(x, y) = x ⬝ᵥ (M *ᵥ y)` on `ℤⁿ`. Every `ℤ`-linear
functional `φ` on `ℤⁿ` is `Q(-, y)` for exactly one `y` if and only if `det M` is a unit of `ℤ`.

Proof: `φ` is the dot product with its vector `w` of basis values, and `Q(-, y)` is the dot
product with `M *ᵥ y`; dot products determine vectors. So the left side says that `M *ᵥ y = w`
has exactly one solution `y` for each `w`, that is, `y ↦ M *ᵥ y` is bijective; then use
`bijective_mulVec_iff_isUnit_det`. -/
theorem perfect_pairing_iff_isUnit_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (∀ φ : (Fin n → ℤ) →ₗ[ℤ] ℤ, ∃! y : Fin n → ℤ, ∀ x : Fin n → ℤ, φ x = x ⬝ᵥ (M *ᵥ y)) ↔
      IsUnit M.det := by
  rw [← bijective_mulVec_iff_isUnit_det, Function.bijective_iff_existsUnique]
  constructor
  · intro h w
    obtain ⟨y, hy, huniq⟩ := h (dotLin w)
    refine ⟨y, eq_of_dotProduct_eq fun x => (hy x).symm, fun y' hy' => huniq y' fun x => ?_⟩
    change x ⬝ᵥ w = x ⬝ᵥ (M *ᵥ y')
    rw [hy']
  · intro h φ
    obtain ⟨y, hy, huniq⟩ := h (fun i => φ (fun j => if i = j then 1 else 0))
    refine ⟨y, fun x => by rw [eq_dotProduct φ x, hy], fun y' hy' => ?_⟩
    refine huniq y' (eq_of_dotProduct_eq fun x => ?_)
    rw [← hy' x, ← eq_dotProduct φ x]

/-- **An integral inverse forces `det M det N = 1`.** If `M * N = 1` over `ℤ` then
`det M * det N = 1`, by multiplicativity of the determinant. -/
theorem det_mul_det_eq_one {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℤ} (h : M * N = 1) :
    M.det * N.det = 1 := by
  rw [← Matrix.det_mul, h, Matrix.det_one]

/-- **An integral inverse forces `det M = ±1`.** If `M * N = 1` over `ℤ`, then `det M` is an
integer with an integer inverse `det N` (`det_mul_det_eq_one`), so `det M = 1` or `det M = -1`. -/
theorem det_eq_one_or_neg_one_of_mul_eq_one {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℤ}
    (h : M * N = 1) : M.det = 1 ∨ M.det = -1 :=
  Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ (det_mul_det_eq_one h))

/-- **Cofactor inverse.** If `det M = 1` or `det M = -1`, then `det M • adj M`, with `adj M` the
adjugate (transposed cofactor) matrix, is a two-sided integral inverse of `M`: the cofactor
formula `M * adj M = adj M * M = det M • 1` and `(det M)² = 1`. -/
theorem mul_det_smul_adjugate {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (h : M.det = 1 ∨ M.det = -1) : M * (M.det • M.adjugate) = 1 ∧ (M.det • M.adjugate) * M = 1 := by
  have hd : M.det * M.det = 1 := by
    rcases h with h | h <;> rw [h] <;> norm_num
  constructor
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hd, one_smul]
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hd, one_smul]

/-- **Reduction modulo two keeps inverses.** If `M * N = 1` over `ℤ`, then the reductions of `M`
and `N` modulo two (entrywise images in `ZMod 2`) still multiply to the identity. -/
theorem map_mul_map_eq_one_zmod_two {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℤ} (h : M * N = 1) :
    M.map (Int.castRingHom (ZMod 2)) * N.map (Int.castRingHom (ZMod 2)) = 1 := by
  rw [← Matrix.map_mul, h]
  exact Matrix.map_one _ (map_zero _) (map_one _)

/-- **The pairing `B(x, y) = 2xy` is not perfect.** No integer `y` has `2 * x * y = x` for all
integers `x`: at `x = 1` this would say `2y = 1`. So `B` misses the functional `x ↦ x`. -/
theorem not_exists_two_mul_eq_self : ¬ ∃ y : ℤ, ∀ x : ℤ, 2 * x * y = x := by
  rintro ⟨y, hy⟩
  have h1 := hy 1
  omega

/-- **Only a multiple extends.** No additive homomorphism `f : ℤ → ℤ` satisfies `f (2m) = m` for
all `m` (it would give `2 f(1) = f(2) = 1`), while the identity satisfies `g (2m) = 2m`: twice
the map `2m ↦ m` on `2ℤ` extends to `ℤ`. -/
theorem half_not_extend_double_extends :
    (¬ ∃ f : ℤ →+ ℤ, ∀ m : ℤ, f (2 * m) = m) ∧ ∃ g : ℤ →+ ℤ, ∀ m : ℤ, g (2 * m) = 2 * m := by
  refine ⟨?_, ⟨AddMonoidHom.id ℤ, fun _ => rfl⟩⟩
  rintro ⟨f, hf⟩
  have h1 := hf 1
  have h2 : f (2 * 1) = f 1 + f 1 := by rw [two_mul, map_add]
  omega

/-- **Torsion evaluates to zero.** If `φ : G → ℤ` is an additive homomorphism and `m • x = 0`
with `m ≠ 0`, then `φ x = 0`: indeed `m * φ x = φ (m • x) = 0` in `ℤ`, and `ℤ` has no zero
divisors. -/
theorem eval_eq_zero_of_torsion {G : Type*} [AddCommGroup G] (φ : G →+ ℤ) {x : G} {m : ℕ}
    (hm : m ≠ 0) (hx : m • x = 0) : φ x = 0 := by
  have h := congrArg φ hx
  rw [map_nsmul, map_zero, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hm)

/-- **The added paths cancel.** Let `src tgt : ι → V` give each edge `e` of a finite family its
initial and final vertex, and let `n e` be integer coefficients forming a one-cycle: at every
vertex `v` the boundary coefficient `∑ₑ n e * ([tgt e = v] - [src e = v])` vanishes. Then for any
assignment `p : V → G` of elements of an abelian group `G` to vertices (the paths `p_v` of the
page), `∑ₑ n e • (p (src e) - p (tgt e)) = 0`.

Proof: regroup by vertices. The coefficient of `p v` is `∑ₑ n e * ([src e = v] - [tgt e = v])`,
minus the boundary coefficient at `v`, which is zero by the cycle hypothesis. -/
theorem sum_smul_sub_eq_zero_of_cycle {ι V G : Type*} [Fintype ι] [DecidableEq V]
    [AddCommGroup G] (src tgt : ι → V) (n : ι → ℤ)
    (hcyc : ∀ v : V,
      (∑ e, n e * ((if tgt e = v then 1 else 0) - (if src e = v then 1 else 0))) = 0)
    (p : V → G) : (∑ e, n e • (p (src e) - p (tgt e))) = 0 := by
  let S : Finset V := Finset.univ.image src ∪ Finset.univ.image tgt
  have hs : ∀ e, src e ∈ S := fun e =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem src (Finset.mem_univ e))
  have ht : ∀ e, tgt e ∈ S := fun e =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem tgt (Finset.mem_univ e))
  have key : ∀ e, n e • (p (src e) - p (tgt e)) =
      ∑ v ∈ S, (-(n e * ((if tgt e = v then 1 else 0) - (if src e = v then 1 else 0)))) • p v := by
    intro e
    simp only [neg_sub, mul_sub, mul_ite, mul_one, mul_zero, sub_smul, ite_smul, zero_smul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, hs e, ht e, ↓reduceIte, smul_sub]
  rw [Finset.sum_congr rfl fun e _ => key e, Finset.sum_comm]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [← Finset.sum_smul, Finset.sum_neg_distrib, hcyc v, neg_zero, zero_smul]

/-- **The sign of the cap boundary formula on a triangle.** Take `p = 1`, the triangle
`c = [0, 1, 2]`, and a one-cochain `α` with values `aᵢⱼ = α([i, j])`. Zero-chains on the vertices
are functions `Fin 3 → ℤ`, with `[i] = Pi.single i 1`; the boundary of an edge is
`∂[i, j] = [j] - [i]`. Then `α ⌢ c = a₀₁ [1, 2]`, `α ⌢ ∂c = (a₁₂ - a₀₂)[2] + a₀₁[1]` and
`(δα) ⌢ c = (a₁₂ - a₀₂ + a₀₁)[2]`, and the boundary formula
`∂(α ⌢ c) = (-1)^p (α ⌢ ∂c - (δα) ⌢ c)` reads
`a₀₁([2] - [1]) = (-1)^1 (((a₁₂ - a₀₂)[2] + a₀₁[1]) - (a₁₂ - a₀₂ + a₀₁)[2])`, proved here. The
three cap values are written out by hand from the face convention of the page; this theorem
checks only the resulting identity of zero-chains. -/
theorem triangle_cap_sign (a01 a02 a12 : ℤ) :
    a01 • ((Pi.single 2 1 : Fin 3 → ℤ) - Pi.single 1 1) =
      (-1 : ℤ) ^ 1 • (((a12 - a02) • (Pi.single 2 1 : Fin 3 → ℤ) + a01 • Pi.single 1 1) -
        (a12 - a02 + a01) • Pi.single 2 1) := by
  rw [pow_one, neg_one_smul]
  module

end RicciFlow.Gauge.LatticeDualUnimodular
