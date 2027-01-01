/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.LinearCombination

/-! # Characteristic vectors of a unimodular integral form

Let `M` be an `n × n` integer matrix and let `B(x, y) = xᵀ M y` be the integral bilinear form
on `ℤⁿ` with Gram matrix `M`. The form is *unimodular* when `det M = ±1`, that is, when
`det M` is a unit of `ℤ`. A vector `c ∈ ℤⁿ` is *characteristic* when
`B(c, x) ≡ B(x, x) (mod 2)` for every `x ∈ ℤⁿ`.

For a symmetric unimodular `M` this file proves:

* (a) `c` is characteristic if and only if `(M c)ᵢ ≡ Mᵢᵢ (mod 2)` for every `i`
  (`characteristic_iff_mulVec_modEq`; unimodularity is not used);
* (b) characteristic vectors exist (`exists_characteristic`); one is `c = M⁻¹ (M₁₁, …, Mₙₙ)`;
* (c) if `c` is characteristic, then the characteristic vectors are exactly `c + 2y`, `y ∈ ℤⁿ`
  (`characteristic_iff_eq_add_two_smul`; symmetry is not used);
* (d) the square `B(c, c)` is independent of the characteristic vector `c` modulo `8`
  (`characteristic_square_modEq_eight`);
* (e) for the standard form `M = 1`, a characteristic vector has odd coordinates, so
  `B(c, c) ≥ n`, with equality exactly when every coordinate is `±1`
  (`identity_characteristic_square_bound`).

The key computation behind (b) is that `x ↦ B(x, x)` is linear modulo `2` when `M` is symmetric:
`B(x, x) = ∑ᵢ Mᵢᵢ xᵢ² + 2 ∑_{i<j} Mᵢⱼ xᵢ xⱼ ≡ ∑ᵢ Mᵢᵢ xᵢ (mod 2)`. Behind (d) is the expansion
`B(c + 2y, c + 2y) = B(c, c) + 4 (B(c, y) + B(y, y))`, where `B(c, y) + B(y, y)` is even because
`c` is characteristic.

Source: Differential Geometry Stacks Project, gauge theory, `gauge-theory/donaldson/`
(sections "parity condition" and "find c") and `gauge-theory/donaldson/elkies.html`
(sections "statement" and "second"), where the class `Q(ξ, ξ) mod 8` of a characteristic vector
is used in Donaldson's theorem and in Elkies' characterization of the standard form.
-/

open Matrix

namespace RicciFlow.Gauge.CharacteristicVectors

/-- Splitting a symmetric double sum. If `a i j = a j i`, then
`∑ᵢ ∑ⱼ aᵢⱼ = ∑ᵢ aᵢᵢ + 2 ∑_{i<j} aᵢⱼ`: the terms with `i > j` repeat those with `i < j`
by the symmetry hypothesis `ha`. -/
theorem sum_sum_eq_diag_add_two_mul {n : ℕ} (a : Fin n → Fin n → ℤ)
    (ha : ∀ i j, a i j = a j i) :
    ∑ i, ∑ j, a i j = ∑ i, a i i + 2 * ∑ i, ∑ j, if i < j then a i j else 0 := by
  have h1 : ∀ i j, a i j = ((if i < j then a i j else 0) + (if j < i then a i j else 0)) +
      (if i = j then a i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt_of_gt h]
    · simp [h]
    · simp [h, h.ne', not_lt_of_gt h]
  have h2 : ∑ i, ∑ j, (if j < i then a i j else 0) =
      ∑ i, ∑ j, (if i < j then a i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [ha]
  have h3 : ∑ i, ∑ j, (if i = j then a i j else 0) = ∑ i, a i i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  calc ∑ i, ∑ j, a i j
      = ∑ i, ∑ j, (((if i < j then a i j else 0) + (if j < i then a i j else 0)) +
          (if i = j then a i j else 0)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j
    _ = (∑ i, ∑ j, (if i < j then a i j else 0) + ∑ i, ∑ j, (if j < i then a i j else 0)) +
          ∑ i, ∑ j, (if i = j then a i j else 0) := by
        simp only [Finset.sum_add_distrib]
    _ = ∑ i, a i i + 2 * ∑ i, ∑ j, if i < j then a i j else 0 := by
        rw [h2, h3]; ring

/-- The square `B(x, x) = xᵀ M x` of a symmetric integral form is linear modulo `2`:
`B(x, x) ≡ ∑ᵢ Mᵢᵢ xᵢ (mod 2)`. The off-diagonal terms pair up by the symmetry `hM`, and
`xᵢ² ≡ xᵢ (mod 2)` on the diagonal. -/
theorem quadratic_modEq_diag {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (hM : M.IsSymm)
    (x : Fin n → ℤ) : x ⬝ᵥ M *ᵥ x ≡ (fun i => M i i) ⬝ᵥ x [ZMOD 2] := by
  have hsym : ∀ i j, M i j = M j i := fun i j => by
    rw [← hM.apply j i]
  have hexp : x ⬝ᵥ M *ᵥ x = ∑ i, ∑ j, x i * M i j * x j := by
    simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  rw [hexp, sum_sum_eq_diag_add_two_mul (fun i j => x i * M i j * x j)
    (fun i j => by rw [hsym]; ring)]
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  have hdiag : ∑ i, x i * M i i * x i - (fun i => M i i) ⬝ᵥ x =
      ∑ i, M i i * (x i * (x i - 1)) := by
    simp only [dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have heven : (2 : ℤ) ∣ ∑ i, M i i * (x i * (x i - 1)) :=
    Finset.dvd_sum fun i _ => Dvd.dvd.mul_left (even_iff_two_dvd.mp (Int.even_mul_pred_self _)) _
  have : ∑ i, x i * M i i * x i + 2 * (∑ i, ∑ j, if i < j then x i * M i j * x j else 0) -
      (fun i => M i i) ⬝ᵥ x =
      ∑ i, M i i * (x i * (x i - 1)) +
        2 * (∑ i, ∑ j, if i < j then x i * M i j * x j else 0) := by
    rw [← hdiag]; ring
  rw [this]
  exact dvd_add heven (dvd_mul_right _ _)

/-- Two integer vectors `u, v` agree modulo `2` coordinatewise exactly when
`u · x ≡ v · x (mod 2)` for every `x ∈ ℤⁿ`. The forward direction tests `x = eᵢ`. -/
theorem forall_dotProduct_modEq_two_iff {n : ℕ} (u v : Fin n → ℤ) :
    (∀ x : Fin n → ℤ, u ⬝ᵥ x ≡ v ⬝ᵥ x [ZMOD 2]) ↔ ∀ i, u i ≡ v i [ZMOD 2] := by
  constructor
  · intro h i
    simpa [dotProduct_single] using h (Pi.single i 1)
  · intro h x
    rw [Int.modEq_iff_dvd]
    have : v ⬝ᵥ x - u ⬝ᵥ x = ∑ i, (v i - u i) * x i := by
      simp only [dotProduct, ← Finset.sum_sub_distrib, sub_mul]
    rw [this]
    exact Finset.dvd_sum fun i _ => Dvd.dvd.mul_right (Int.modEq_iff_dvd.mp (h i)) _

/-- (a) For a symmetric integral matrix `M`, the vector `c` is characteristic for
`B(x, y) = xᵀ M y` if and only if `M c ≡ (M₁₁, …, Mₙₙ) (mod 2)` coordinatewise.
Symmetry `hM` is used twice: to write `B(c, x) = (M c) · x`, and to make `B(x, x)` linear
modulo `2`. Unimodularity is not needed. -/
theorem characteristic_iff_mulVec_modEq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (hM : M.IsSymm)
    (c : Fin n → ℤ) :
    (∀ x : Fin n → ℤ, c ⬝ᵥ M *ᵥ x ≡ x ⬝ᵥ M *ᵥ x [ZMOD 2]) ↔
      ∀ i : Fin n, (M *ᵥ c) i ≡ M i i [ZMOD 2] := by
  have hcx : ∀ x : Fin n → ℤ, c ⬝ᵥ M *ᵥ x = (M *ᵥ c) ⬝ᵥ x := fun x => by
    rw [dotProduct_mulVec, ← vecMul_transpose, hM.eq]
  rw [← forall_dotProduct_modEq_two_iff (M *ᵥ c) (fun i => M i i)]
  refine forall_congr' fun x => ?_
  rw [hcx]
  exact ⟨fun h => h.trans (quadratic_modEq_diag M hM x),
    fun h => h.trans (quadratic_modEq_diag M hM x).symm⟩

/-- (b) Existence. A symmetric integral matrix `M` with `det M = ±1` (`IsUnit M.det`) has a
characteristic vector `c`: `B(c, x) ≡ B(x, x) (mod 2)` for all `x`. The witness is
`c = M⁻¹ (M₁₁, …, Mₙₙ)`, which is integral because `det M` is a unit (`hdet`). Then
`B(c, x) = ∑ᵢ Mᵢᵢ xᵢ`, and symmetry (`hM`) gives `B(x, x) ≡ ∑ᵢ Mᵢᵢ xᵢ (mod 2)`. -/
theorem exists_characteristic {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (hM : M.IsSymm)
    (hdet : IsUnit M.det) :
    ∃ c : Fin n → ℤ, ∀ x : Fin n → ℤ, c ⬝ᵥ M *ᵥ x ≡ x ⬝ᵥ M *ᵥ x [ZMOD 2] := by
  refine ⟨(fun i => M i i) ᵥ* M⁻¹, fun x => ?_⟩
  rw [dotProduct_mulVec, vecMul_vecMul, nonsing_inv_mul M hdet, vecMul_one]
  exact (quadratic_modEq_diag M hM x).symm

/-- (c) Characteristic vectors form one coset of `2ℤⁿ`. If `det M = ±1` (`hdet`) and `c` is
characteristic, then `c'` is characteristic if and only if `c' = c + 2y` for some `y ∈ ℤⁿ`.
The converse direction holds for every `M`: `B(c + 2y, x) = B(c, x) + 2 B(y, x)`. For the
forward direction, `w = c' - c` satisfies `B(w, x) ≡ 0 (mod 2)` for all `x`, so `wᵀ M = 2 z`
for an integer vector `z`; since `M⁻¹` is integral (`hdet`), `w = 2 (zᵀ M⁻¹)`. Symmetry is
not needed. -/
theorem characteristic_iff_eq_add_two_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hdet : IsUnit M.det) (c : Fin n → ℤ)
    (hc : ∀ x : Fin n → ℤ, c ⬝ᵥ M *ᵥ x ≡ x ⬝ᵥ M *ᵥ x [ZMOD 2]) (c' : Fin n → ℤ) :
    (∀ x : Fin n → ℤ, c' ⬝ᵥ M *ᵥ x ≡ x ⬝ᵥ M *ᵥ x [ZMOD 2]) ↔
      ∃ y : Fin n → ℤ, c' = c + (2 : ℤ) • y := by
  constructor
  · intro hc'
    set w := c' - c with hw
    have hdiv : ∀ j, (2 : ℤ) ∣ (w ᵥ* M) j := by
      intro j
      have h := (hc (Pi.single j 1)).trans (hc' (Pi.single j 1)).symm
      rw [dotProduct_mulVec, dotProduct_mulVec, dotProduct_single, dotProduct_single,
        mul_one, mul_one] at h
      rw [hw, sub_vecMul, Pi.sub_apply]
      exact Int.modEq_iff_dvd.mp h
    set z : Fin n → ℤ := fun j => (w ᵥ* M) j / 2 with hz
    have hwM : w ᵥ* M = (2 : ℤ) • z := by
      funext j
      simp only [hz, Pi.smul_apply, smul_eq_mul]
      exact (Int.mul_ediv_cancel' (hdiv j)).symm
    refine ⟨z ᵥ* M⁻¹, ?_⟩
    have hwinv : w = (2 : ℤ) • (z ᵥ* M⁻¹) := by
      calc w = w ᵥ* (M * M⁻¹) := by
            rw [mul_nonsing_inv M hdet, vecMul_one]
        _ = (w ᵥ* M) ᵥ* M⁻¹ := (vecMul_vecMul _ _ _).symm
        _ = (2 : ℤ) • (z ᵥ* M⁻¹) := by rw [hwM, smul_vecMul]
    rw [← hwinv, hw, add_sub_cancel]
  · rintro ⟨y, rfl⟩ x
    refine Int.ModEq.trans ?_ (hc x)
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, Int.modEq_iff_dvd]
    exact ⟨-(y ⬝ᵥ M *ᵥ x), by ring⟩

/-- (d) The square of a characteristic vector is well defined modulo `8`. Let `M` be symmetric
(`hM`) with `det M = ±1` (`hdet`), and let `c, c'` be characteristic. Then
`B(c, c) ≡ B(c', c') (mod 8)`. By (c), which uses `hdet`, `c' = c + 2y`. Symmetry gives
`B(c', c') = B(c, c) + 4 (B(c, y) + B(y, y))`, and `B(c, y) + B(y, y)` is even because `c` is
characteristic (test `x = y`). -/
theorem characteristic_square_modEq_eight {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hM : M.IsSymm) (hdet : IsUnit M.det) (c c' : Fin n → ℤ)
    (hc : ∀ x : Fin n → ℤ, c ⬝ᵥ M *ᵥ x ≡ x ⬝ᵥ M *ᵥ x [ZMOD 2])
    (hc' : ∀ x : Fin n → ℤ, c' ⬝ᵥ M *ᵥ x ≡ x ⬝ᵥ M *ᵥ x [ZMOD 2]) :
    c ⬝ᵥ M *ᵥ c ≡ c' ⬝ᵥ M *ᵥ c' [ZMOD 8] := by
  obtain ⟨y, rfl⟩ := (characteristic_iff_eq_add_two_smul M hdet c hc c').mp hc'
  have hyc : y ⬝ᵥ M *ᵥ c = c ⬝ᵥ M *ᵥ y := by
    rw [dotProduct_mulVec, ← vecMul_transpose, hM.eq, dotProduct_comm]
  have hexp : (c + (2 : ℤ) • y) ⬝ᵥ M *ᵥ (c + (2 : ℤ) • y) =
      c ⬝ᵥ M *ᵥ c + 4 * (c ⬝ᵥ M *ᵥ y + y ⬝ᵥ M *ᵥ y) := by
    rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, hyc]
    simp only [smul_eq_mul]
    ring
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (hc y)
  rw [hexp, Int.modEq_iff_dvd]
  exact ⟨c ⬝ᵥ M *ᵥ y + k, by linear_combination 4 * hk⟩

/-- (e) The standard form `B(x, y) = x · y` (Gram matrix `1`). A characteristic vector `c` has
every coordinate odd, by (a). Hence `B(c, c) = ∑ᵢ cᵢ² ≥ n`, and equality holds exactly when
every `cᵢ = ±1`. This is the bound `Q(ξ, ξ) ≥ n` used in Donaldson's and Elkies' theorems. -/
theorem identity_characteristic_square_bound {n : ℕ} (c : Fin n → ℤ)
    (hc : ∀ x : Fin n → ℤ, c ⬝ᵥ (1 : Matrix (Fin n) (Fin n) ℤ) *ᵥ x ≡
      x ⬝ᵥ (1 : Matrix (Fin n) (Fin n) ℤ) *ᵥ x [ZMOD 2]) :
    (n : ℤ) ≤ c ⬝ᵥ (1 : Matrix (Fin n) (Fin n) ℤ) *ᵥ c ∧
      (c ⬝ᵥ (1 : Matrix (Fin n) (Fin n) ℤ) *ᵥ c = n ↔ ∀ i : Fin n, c i = 1 ∨ c i = -1) := by
  have hodd : ∀ i, c i ≡ 1 [ZMOD 2] := by
    intro i
    simpa using (characteristic_iff_mulVec_modEq 1 isSymm_one c).mp hc i
  have hsq : ∀ i, 0 ≤ c i * c i - 1 := by
    intro i
    have hne : c i ≠ 0 := by
      intro h0
      have := hodd i
      rw [h0] at this
      exact absurd this (by decide)
    have : 1 ≤ |c i| := Int.one_le_abs hne
    nlinarith [abs_mul_abs_self (c i), abs_nonneg (c i)]
  have hsum : c ⬝ᵥ (1 : Matrix (Fin n) (Fin n) ℤ) *ᵥ c - n = ∑ i, (c i * c i - 1) := by
    simp [one_mulVec, dotProduct, Finset.sum_sub_distrib]
  refine ⟨?_, ?_⟩
  · have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hsq i
    linarith
  · rw [← sub_eq_zero, hsum, Finset.sum_eq_zero_iff_of_nonneg fun i _ => hsq i]
    simp only [Finset.mem_univ, true_implies, sub_eq_zero, mul_self_eq_one_iff]

end RicciFlow.Gauge.CharacteristicVectors
