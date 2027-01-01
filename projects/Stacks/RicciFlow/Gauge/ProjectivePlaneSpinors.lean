/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Counting the spinᶜ index on the complex projective plane

Source: Differential Geometry Stacks Project, complex geometry, holomorphic vector bundles,
`projective-plane.html` (ids `result`, `count`, `monomials`).

On `ℂℙ²` the canonical bundle is `K = 𝒪(-3)`. Twisting the canonical spinᶜ structure by
`E = 𝒪(m)` gives a spinᶜ structure whose determinant line is `K⁻¹ ⊗ E² = 𝒪(d)` with
determinant degree `d = 2m + 3`. The text identifies the index of its Dirac operator with
`h⁰(𝒪(m)) - h¹(𝒪(m)) + h²(𝒪(m))`, where `h²(𝒪(m)) = h⁰(K ⊗ E*) = h⁰(𝒪(-m - 3))` by Serre
duality, and shows that the index is `k = (m + 1)(m + 2)/2 = (d² - 1)/8`.
This file proves the counting half of that statement; the sheaf cohomology is not formalized.

* Monomials. The sections of `𝒪(m)`, `m ≥ 0`, are the homogeneous polynomials of degree `m`
  in three coordinates `z₀, z₁, z₂`. A monomial `z₀^a z₁^b z₂^c` with `a + b + c = m` is the
  same as a multiset of size `m` in a three-element set, so the number of monomials is
  `(m + 2).choose 2 = (m + 1)(m + 2)/2` (stars and bars): `card_sym_fin_three`,
  `card_antidiagonalTuple_three`, `choose_two_eq`. Over any field `K` the space of
  homogeneous polynomials of degree `m` in three variables has this dimension:
  `finrank_homogeneousSubmodule_fin_three`.
* The index polynomial `index m = (m + 1)(m + 2)/2` on `ℤ`. The division is exact
  (`two_mul_index`), `8 · index m = d² - 1` with `d = 2m + 3` (`eight_mul_index`), the
  Serre symmetry `m ↦ -m - 3` (that is, `d ↦ -d`) fixes it (`index_neg_sub_three`), it
  vanishes at `m = -1, -2` (`d = ±1`), and it equals the monomial count of degree `m`
  for `m ≥ 0` and of degree `-m - 3` for `m ≤ -3` (`index_eq_card_of_nonneg`,
  `index_eq_card_of_le`).
* Parity. Every determinant degree `d = 2m + 3` is odd, every odd `d` arises from exactly
  one `m`, and `8 ∣ d² - 1` for odd `d`; for even `d`, `d² - 1` is odd, so `(d² - 1)/8`
  would not be an integer (`not_two_dvd_sq_sub_one_of_even`).
-/

namespace RicciFlow.Gauge.ProjectivePlaneSpinors

/-! ### Monomials of degree `m` in three homogeneous coordinates -/

/-- Stars and bars in three colours: the multisets of size `m` drawn from a three-element
set, that is, the monomials `z₀^a z₁^b z₂^c` with `a + b + c = m`, number
`(m + 2).choose 2`. -/
theorem card_sym_fin_three (m : ℕ) : Fintype.card (Sym (Fin 3) m) = (m + 2).choose 2 := by
  rw [Sym.card_sym_eq_choose, Fintype.card_fin, show 3 + m - 1 = m + 2 by omega,
    Nat.choose_symm_add]

/-- The binomial coefficient `(m + 2).choose 2` is the triangular number
`(m + 1)(m + 2)/2`; the natural-number division is exact. -/
theorem choose_two_eq (m : ℕ) : (m + 2).choose 2 = (m + 1) * (m + 2) / 2 := by
  rw [Nat.choose_two_right, show m + 2 - 1 = m + 1 by omega, Nat.mul_comm]

/-- The exponent vectors `(a, b, c) ∈ ℕ³` with `a + b + c = m`, which index the monomials
of degree `m` in three homogeneous coordinates, number `(m + 2).choose 2`. -/
theorem card_antidiagonalTuple_three (m : ℕ) :
    (Finset.Nat.antidiagonalTuple 3 m).card = (m + 2).choose 2 := by
  rw [← card_sym_fin_three, ← Fintype.card_coe]
  exact Fintype.card_congr
    ((Equiv.subtypeEquivRight fun _ => Finset.Nat.mem_antidiagonalTuple).trans
      (Sym.equivNatSumOfFintype (Fin 3) m).symm)

/-- Over any field `K`, the homogeneous polynomials of degree `m` in three variables form a
vector space of dimension `(m + 2).choose 2`: the monomials of degree `m` are a basis. -/
theorem finrank_homogeneousSubmodule_fin_three (K : Type*) [Field K] (m : ℕ) :
    Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin 3) K m) = (m + 2).choose 2 := by
  classical
  -- exponent vectors of total degree `m` correspond to multisets of size `m`
  let e : {d : Fin 3 →₀ ℕ | d.degree = m} ≃ Sym (Fin 3) m :=
    ((Sym.equivNatSum (Fin 3) m).trans (Equiv.subtypeEquivRight fun P => by
      change _ ↔ Finsupp.degree P = m
      rw [Finsupp.degree_apply]; rfl)).symm
  have : Fintype {d : Fin 3 →₀ ℕ | d.degree = m} := Fintype.ofEquiv _ e.symm
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported,
    (AddMonoidAlgebra.supportedEquivFinsupp _).finrank_eq, Module.finrank_finsupp_self,
    Fintype.card_congr e, card_sym_fin_three]

/-! ### The index polynomial -/

/-- The index polynomial `k(m) = (m + 1)(m + 2)/2` on `ℤ`, for the spinᶜ structure on `ℂℙ²`
twisted by `𝒪(m)`, of determinant degree `d = 2m + 3`. The integer division is exact
(`two_mul_index`), and `k(m) = (d² - 1)/8` (`eight_mul_index`). -/
def index (m : ℤ) : ℤ := (m + 1) * (m + 2) / 2

/-- The division in `index` is exact: one of the consecutive integers `m + 1`, `m + 2` is
even. -/
theorem two_mul_index (m : ℤ) : 2 * index m = (m + 1) * (m + 2) := by
  have h : (2 : ℤ) ∣ (m + 1) * (m + 2) := by
    rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(k + k + 1) * (k + 1), by ring⟩
    · exact ⟨(k + 1) * (2 * k + 3), by ring⟩
  exact Int.mul_ediv_cancel' h

/-- With determinant degree `d = 2m + 3`, the index is `(d² - 1)/8`:
`d² - 1 = (2m + 2)(2m + 4) = 4(m + 1)(m + 2) = 8 k(m)`. -/
theorem eight_mul_index (m : ℤ) : 8 * index m = (2 * m + 3) ^ 2 - 1 := by
  linear_combination 4 * two_mul_index m

/-- Serre symmetry: `m ↦ -m - 3`, which is `E ↦ K ⊗ E*` and `d ↦ -d`, fixes the index,
since `(-m - 2)(-m - 1) = (m + 1)(m + 2)`. -/
theorem index_neg_sub_three (m : ℤ) : index (-m - 3) = index m := by
  unfold index; congr 1; ring

/-- At `m = -1` (determinant degree `d = 1`) the index vanishes. -/
theorem index_neg_one : index (-1) = 0 := by decide

/-- At `m = -2` (determinant degree `d = -1`) the index vanishes. -/
theorem index_neg_two : index (-2) = 0 := by decide

/-- For `m ≥ 0` the index is the number of monomials of degree `m` in three homogeneous
coordinates, that is, `h⁰(𝒪(m))`. The hypothesis `0 ≤ m` lets `m` be a natural number. -/
theorem index_eq_card_of_nonneg {m : ℤ} (hm : 0 ≤ m) :
    index m = Fintype.card (Sym (Fin 3) m.toNat) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  rw [Int.toNat_natCast, card_sym_fin_three, choose_two_eq, Int.natCast_div, index]
  push_cast
  rfl

/-- For `m ≤ -3` the index is the number of monomials of degree `-m - 3 ≥ 0`, that is,
`h⁰(K ⊗ E*) = h⁰(𝒪(-m - 3))`, the degree-two part. The hypothesis `m ≤ -3` makes
`-m - 3` nonnegative. -/
theorem index_eq_card_of_le {m : ℤ} (hm : m ≤ -3) :
    index m = Fintype.card (Sym (Fin 3) (-m - 3).toNat) := by
  rw [← index_neg_sub_three, index_eq_card_of_nonneg (by omega)]

/-! ### Parity of the determinant degree -/

/-- Every determinant degree `d = 2m + 3` is odd. -/
theorem odd_two_mul_add_three (m : ℤ) : Odd (2 * m + 3) := ⟨m + 1, by ring⟩

/-- For odd `d = 2k + 1`, `d² - 1 = 4k(k + 1)` is divisible by `8`; here it is written as
`8 · index (k - 1)`. -/
theorem eight_dvd_sq_sub_one {d : ℤ} (hd : Odd d) : 8 ∣ d ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := hd
  exact ⟨index (k - 1), by linear_combination (-1 : ℤ) * eight_mul_index (k - 1)⟩

/-- The map `m ↦ 2m + 3` is a bijection from `ℤ` onto the odd integers: `d` is odd exactly
when it is `2m + 3` for a unique `m`. -/
theorem odd_iff_existsUnique (d : ℤ) : Odd d ↔ ∃! m : ℤ, 2 * m + 3 = d := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k - 1, by ring, fun y hy => by omega⟩
  · rintro ⟨m, rfl, -⟩
    exact odd_two_mul_add_three m

/-- The index as a function of an odd determinant degree `d`: with `m = (d - 3)/2` (an exact
division since `d` is odd), `8 k(m) = d² - 1`. -/
theorem eight_mul_index_of_odd {d : ℤ} (hd : Odd d) :
    8 * index ((d - 3) / 2) = d ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := hd
  rw [show (2 * k + 1 - 3) / 2 = k - 1 by omega, eight_mul_index]; ring

/-- Contrast: for an even determinant degree `d`, `d² - 1` is odd, so `(d² - 1)/8` is not an
integer. This is why the determinant line of a spinᶜ structure on `ℂℙ²` has odd degree. -/
theorem not_two_dvd_sq_sub_one_of_even {d : ℤ} (hd : Even d) : ¬ 2 ∣ d ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := hd
  rintro ⟨j, hj⟩
  obtain ⟨t, ht⟩ : ∃ t : ℤ, 2 * t = 1 := ⟨2 * k * k - j, by linear_combination hj⟩
  omega

end RicciFlow.Gauge.ProjectivePlaneSpinors
