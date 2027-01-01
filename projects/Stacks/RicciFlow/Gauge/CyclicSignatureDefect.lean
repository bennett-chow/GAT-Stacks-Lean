/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The signature defect of a cyclic quotient of `S³`, in integers

Let `q ≥ 2` and let `h` be prime to `q`. The cyclic group `ℤ_q` acts freely on `S³ ⊂ ℂ²` by
`ζ · (z, w) = (ζ z, ζ^h w)`, `ζ = e^{2πi/q}`; the rotation weights are `(1, h)`. The
signature defect of the quotient `S³/ℤ_q` is the finite cotangent sum
`η = (1/q) ∑_{t=1}^{q-1} cot(πt/q) cot(πht/q)`. Writing `r j = h j mod q`, a finite Fourier
calculation (`rotation.html#finite-sum`, Dedekind) turns it into the integer expression

`η = D / q²`, where `D = ∑_{j=1}^{q-1} (2j - q)(2 r j - q)`.

This file takes `D` (`defect q h`) as the definition and proves, in integers:

* (a) `j ↦ h j mod q` permutes `{1, …, q - 1}` when `h` is prime to `q` (`bijOn_mul_mod`), so
  any sum over `j` may be taken over `r j` instead (`sum_comp_mul_mod`);
* (b) `D = 4P - q²(q - 1)` with `P = ∑ j · r j` (`defect_eq`), i.e.
  `η = 4P/q² - (q - 1)` (`eta_eq`);
* (c) for the scalar weights `h = 1`: `3D = q(q - 1)(q - 2)` (`three_mul_defect_one`), the
  integer form of `∑_{t=1}^{q-1} cot²(πt/q) = (q - 1)(q - 2)/3`;
* (d) if the positive equality `3η = +2(1 - 1/q)` holds in the rational-homology-ball bound
  `3|η| ≤ 2(1 - 1/q)` (equivalently `3D = 2q(q - 1)`, `three_mul_eta_eq_iff`), then
  `q ∣ (h + 1)²` (`dvd_add_one_sq_of_three_mul_defect_eq`). The sign matters: for
  `(q, h) = (9, 7)` the negative equality `3D = -2q(q - 1)` holds and `9 ∤ 8²`;
* (e) the worked values `D(5,1) = 20`, `D(5,2) = 0`, `D(3,1) = 2`, `D(3,2) = -2`,
  `D(9,1) = 168`, `D(9,2) = D(9,5) = 48`, `D(4,1) = 8`, `D(8,3) = 16` (`defect_values`).

The trigonometric step `η = D/q²` is a separate written input to this module, which defines
the rational quantity by the integer sum. The Lean check `rotation_quotient` linked from the
index-theorems Lean page covers only one rotation: for `sin a, sin b ≠ 0` it reduces that
rotation's numerator divided by its determinant factor to `cot a cot b`. The passage from the
sum of cotangent products to `D/q²` is the further finite Fourier calculation of
`rotation.html#finite-sum`, which is not formalized.

Source: Differential Geometry Stacks Project, geometric analysis,
`index-theorems/rotation.html` (sections "finite-sum", "integer-sum", "necessary", "example").
-/

namespace RicciFlow.Gauge.CyclicSignatureDefect

open Finset

/-- The integer signature defect numerator of `S³/ℤ_q` with rotation weights `(1, h)`:
`D(q, h) = ∑_{0 < j < q} (2j - q)(2 r - q)` with `r = h j mod q ∈ [0, q)`. The factors
`(2j - q)/(2q)` and `(2r - q)/(2q)` are the sawtooth values `((j/q))` and `((hj/q))`, so
`D/(4q²)` is the Dedekind sum `s(h, q)` and `η = D/q²` (see `eta`). -/
def defect (q h : ℕ) : ℤ :=
  ∑ j ∈ Finset.Ioo 0 q, (2 * (j : ℤ) - q) * (2 * ((h * j % q : ℕ) : ℤ) - q)

/-- The cross sum `P(q, h) = ∑_{0 < j < q} j · (h j mod q)`. -/
def crossSum (q h : ℕ) : ℤ :=
  ∑ j ∈ Finset.Ioo 0 q, (j : ℤ) * ((h * j % q : ℕ) : ℤ)

/-- The signature defect `η = D(q, h)/q²` as a rational number. For `q = 0` this is the junk
value `0`; every statement about `eta` assumes `q ≠ 0`. -/
def eta (q h : ℕ) : ℚ := (defect q h : ℚ) / (q : ℚ) ^ 2

/-- (a) If `h` is prime to `q`, then `j ↦ h j mod q` is a bijection of `{1, …, q - 1}`.
The residue is nonzero because `q ∣ h j` with `gcd(q, h) = 1` would give `q ∣ j`, impossible
for `0 < j < q`; it is injective because `h` can be cancelled modulo `q` (coprimality again);
an injective self-map of a finite set is a bijection. -/
theorem bijOn_mul_mod {q h : ℕ} (hc : Nat.Coprime h q) :
    Set.BijOn (fun j => h * j % q) (Set.Ioo 0 q) (Set.Ioo 0 q) := by
  have hmaps : Set.MapsTo (fun j => h * j % q) (Set.Ioo 0 q) (Set.Ioo 0 q) := by
    intro j hj
    obtain ⟨hj0, hjq⟩ := hj
    refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, Nat.mod_lt _ (by omega)⟩
    have hqj : q ∣ j := hc.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h0)
    exact absurd (Nat.le_of_dvd hj0 hqj) (by omega)
  have hinj : Set.InjOn (fun j => h * j % q) (Set.Ioo 0 q) := by
    intro a ha b hb hab
    have hm : a ≡ b [MOD q] := Nat.ModEq.cancel_left_of_coprime hc.symm hab
    obtain ⟨-, haq⟩ := ha
    obtain ⟨-, hbq⟩ := hb
    rwa [Nat.ModEq, Nat.mod_eq_of_lt haq, Nat.mod_eq_of_lt hbq] at hm
  exact ((Set.finite_Ioo 0 q).injOn_iff_bijOn_of_mapsTo hmaps).mp hinj

/-- (a) Reindexing by the permutation `j ↦ h j mod q` (`h` prime to `q`): for every function
`f`, `∑_{0<j<q} f(h j mod q) = ∑_{0<j<q} f(j)`. -/
theorem sum_comp_mul_mod {M : Type*} [AddCommMonoid M] {q h : ℕ} (hc : Nat.Coprime h q)
    (f : ℕ → M) : ∑ j ∈ Finset.Ioo 0 q, f (h * j % q) = ∑ j ∈ Finset.Ioo 0 q, f j := by
  have hb := bijOn_mul_mod hc
  rw [← Finset.coe_Ioo] at hb
  exact Finset.sum_nbij (fun j => h * j % q) (fun a ha => hb.mapsTo ha) hb.injOn hb.surjOn
    (fun _ _ => rfl)

/-- A sum over `0 < j < q` equals the sum over `0 ≤ j < q` when the `j = 0` term vanishes. -/
theorem sum_Ioo_eq_sum_range {M : Type*} [AddCommMonoid M] (q : ℕ) (f : ℕ → M)
    (hf : f 0 = 0) : ∑ j ∈ Finset.Ioo 0 q, f j = ∑ j ∈ Finset.range q, f j := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hq, hf, zero_add,
      Finset.Ico_add_one_left_eq_Ioo]

/-- `2 ∑_{0<j<q} j = q(q - 1)`. -/
theorem two_mul_sum_Ioo_id (q : ℕ) :
    2 * ∑ j ∈ Finset.Ioo 0 q, (j : ℤ) = (q : ℤ) * ((q : ℤ) - 1) := by
  have e : ∑ j ∈ Finset.Ioo 0 q, (j : ℤ) = ∑ j ∈ Finset.range q, (j : ℤ) :=
    sum_Ioo_eq_sum_range q _ (by simp)
  rw [e]
  clear e
  induction q with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- `6 ∑_{0<j<q} j² = q(q - 1)(2q - 1)`. -/
theorem six_mul_sum_Ioo_sq (q : ℕ) :
    6 * ∑ j ∈ Finset.Ioo 0 q, (j : ℤ) ^ 2 = (q : ℤ) * ((q : ℤ) - 1) * (2 * (q : ℤ) - 1) := by
  have e : ∑ j ∈ Finset.Ioo 0 q, (j : ℤ) ^ 2 = ∑ j ∈ Finset.range q, (j : ℤ) ^ 2 :=
    sum_Ioo_eq_sum_range q _ (by simp)
  rw [e]
  clear e
  induction q with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- The constant term: `∑_{0<j<q} q² = q²(q - 1)` (there are `q - 1` indices; both sides
vanish for `q = 0`). -/
theorem sum_Ioo_sq_const (q : ℕ) :
    ∑ _j ∈ Finset.Ioo 0 q, (q : ℤ) ^ 2 = (q : ℤ) ^ 2 * ((q : ℤ) - 1) := by
  rcases q with _ | n
  · simp
  · simp only [Finset.sum_const, Nat.card_Ioo, Nat.sub_zero, Nat.add_sub_cancel, nsmul_eq_mul]
    push_cast
    ring

/-- (b) For `h` prime to `q`: `D = 4P - q²(q - 1)`. Expanding `(2j - q)(2r - q)` gives
`D = 4P - 2q ∑ j - 2q ∑ r + q²(q - 1)`; coprimality gives `∑ r = ∑ j` (part (a)), and
`2 ∑ j = q(q - 1)`. -/
theorem defect_eq {q h : ℕ} (hc : Nat.Coprime h q) :
    defect q h = 4 * crossSum q h - (q : ℤ) ^ 2 * ((q : ℤ) - 1) := by
  have h1 := two_mul_sum_Ioo_id q
  have hr : ∑ j ∈ Finset.Ioo 0 q, ((h * j % q : ℕ) : ℤ) = ∑ j ∈ Finset.Ioo 0 q, (j : ℤ) :=
    sum_comp_mul_mod hc _
  have hpt : ∀ j ∈ Finset.Ioo 0 q, (2 * (j : ℤ) - q) * (2 * ((h * j % q : ℕ) : ℤ) - q) =
      4 * ((j : ℤ) * ((h * j % q : ℕ) : ℤ)) - 2 * (q : ℤ) * (j : ℤ)
        - 2 * (q : ℤ) * ((h * j % q : ℕ) : ℤ) + (q : ℤ) ^ 2 := fun j _ => by ring
  unfold defect crossSum
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hr,
    sum_Ioo_sq_const]
  linear_combination (-2 * (q : ℤ)) * h1

/-- (b) In rational form, for `h` prime to `q` and `q ≠ 0`: `η = 4P/q² - (q - 1)`. -/
theorem eta_eq {q h : ℕ} (hc : Nat.Coprime h q) (hq : q ≠ 0) :
    eta q h = 4 * (crossSum q h : ℚ) / (q : ℚ) ^ 2 - ((q : ℚ) - 1) := by
  have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  unfold eta
  rw [defect_eq hc]
  push_cast
  field_simp

/-- (c) Scalar weights `h = 1`: `3 D(q, 1) = q(q - 1)(q - 2)`. Here `r = j`, so
`D = ∑ (2j - q)² = 4 ∑ j² - 4q ∑ j + q²(q - 1)`, and the two power sums give the value. -/
theorem three_mul_defect_one (q : ℕ) :
    3 * defect q 1 = (q : ℤ) * ((q : ℤ) - 1) * ((q : ℤ) - 2) := by
  have hpt : ∀ j ∈ Finset.Ioo 0 q, (2 * (j : ℤ) - q) * (2 * ((1 * j % q : ℕ) : ℤ) - q) =
      4 * (j : ℤ) ^ 2 - 4 * (q : ℤ) * (j : ℤ) + (q : ℤ) ^ 2 := by
    intro j hj
    rw [Finset.mem_Ioo] at hj
    rw [one_mul, Nat.mod_eq_of_lt hj.2]
    ring
  unfold defect
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_Ioo_sq_const]
  linear_combination 2 * six_mul_sum_Ioo_sq q - 6 * (q : ℤ) * two_mul_sum_Ioo_id q

/-- For `q ≠ 0`, equality `3η = 2(1 - 1/q)` in the rational-homology-ball bound is the integer
equation `3D = 2q(q - 1)` (multiply by `q²`). -/
theorem three_mul_eta_eq_iff {q h : ℕ} (hq : q ≠ 0) :
    3 * eta q h = 2 * (1 - 1 / (q : ℚ)) ↔ 3 * defect q h = 2 * (q : ℤ) * ((q : ℤ) - 1) := by
  have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  unfold eta
  constructor
  · intro e
    have e' : (3 * defect q h : ℚ) = 2 * q * (q - 1) := by
      field_simp at e
      linear_combination e
    exact_mod_cast e'
  · intro e
    have e' : (3 * defect q h : ℚ) = 2 * q * (q - 1) := by exact_mod_cast e
    field_simp
    linear_combination e'

/-- (d) Necessity: if `h` is prime to `q > 0` and `3D = 2q(q - 1)` (equality in the bound),
then `q ∣ (h + 1)²`.

Write `S = ∑ j²`, `P = ∑ j r`. Since `q ∣ h j - r`, we get `q² ∣ ∑ (h j - r)² = (h² + 1) S - 2hP`
(coprimality: `∑ r² = S`). Multiply by `6` and insert `6S = q(q - 1)(2q - 1)` and
`12P = q(q - 1)(3q + 2)` (equality with part (b)): `q² ∣ q(q - 1) Y` with
`Y = (h² + 1)(2q - 1) - h(3q + 2)`. Cancel one `q` (here `q ≠ 0`): `q ∣ (q - 1) Y`, and
`(q - 1) Y ≡ -Y ≡ (h² + 1) + 2h = (h + 1)² (mod q)`. No inverse of `2` or `3` modulo `q` is
used. -/
theorem dvd_add_one_sq_of_three_mul_defect_eq {q h : ℕ} (hc : Nat.Coprime h q) (hq : q ≠ 0)
    (heq : 3 * defect q h = 2 * (q : ℤ) * ((q : ℤ) - 1)) : (q : ℤ) ∣ ((h : ℤ) + 1) ^ 2 := by
  have hq' : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  rw [defect_eq hc] at heq
  have hS := six_mul_sum_Ioo_sq q
  have hR : ∑ j ∈ Finset.Ioo 0 q, ((h * j % q : ℕ) : ℤ) ^ 2 =
      ∑ j ∈ Finset.Ioo 0 q, (j : ℤ) ^ 2 := sum_comp_mul_mod hc (fun j : ℕ => (j : ℤ) ^ 2)
  have hdiv : ∀ j ∈ Finset.Ioo 0 q,
      (q : ℤ) ^ 2 ∣ ((h : ℤ) * (j : ℤ) - ((h * j % q : ℕ) : ℤ)) ^ 2 := by
    intro j _
    rw [Int.natCast_emod, Nat.cast_mul]
    exact pow_dvd_pow_of_dvd (Int.ModEq.dvd (Int.mod_modEq _ _)) 2
  have hpt : ∀ j ∈ Finset.Ioo 0 q, ((h : ℤ) * (j : ℤ) - ((h * j % q : ℕ) : ℤ)) ^ 2 =
      (h : ℤ) ^ 2 * (j : ℤ) ^ 2 - 2 * (h : ℤ) * ((j : ℤ) * ((h * j % q : ℕ) : ℤ))
        + ((h * j % q : ℕ) : ℤ) ^ 2 := fun j _ => by ring
  have hsum := Finset.dvd_sum hdiv
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hR] at hsum
  obtain ⟨k, hk⟩ := hsum
  unfold crossSum at heq
  set S := ∑ j ∈ Finset.Ioo 0 q, (j : ℤ) ^ 2
  set P := ∑ j ∈ Finset.Ioo 0 q, (j : ℤ) * ((h * j % q : ℕ) : ℤ)
  set Y : ℤ := ((h : ℤ) ^ 2 + 1) * (2 * q - 1) - h * (3 * q + 2) with hYdef
  have hY : ((q : ℤ) - 1) * Y = 6 * q * k := by
    apply mul_left_cancel₀ hq'
    linear_combination 6 * hk - ((h : ℤ) ^ 2 + 1) * hS + (h : ℤ) * heq
  exact ⟨6 * k - Y + 2 * (h : ℤ) ^ 2 + 2 - 3 * h, by linear_combination hY⟩

/-- (e) Worked values of `D(q, h)`: `q = 5` (`η = 4/5` and `0`), `q = 3` (`η = ±2/9`), `q = 9`
(`h = 1` gives `η = 56/27`; `h = 2, 5` give `η = 16/27`, equality), `q = 4, h = 1`
(`η = 1/2`, equality), and `q = 8, h = 3` (`η = 1/4`, not equality although `8 ∣ (3 + 1)²`). -/
theorem defect_values :
    defect 5 1 = 20 ∧ defect 5 2 = 0 ∧ defect 3 1 = 2 ∧ defect 3 2 = -2 ∧ defect 9 1 = 168 ∧
      defect 9 2 = 48 ∧ defect 9 5 = 48 ∧ defect 4 1 = 8 ∧ defect 8 3 = 16 := by
  decide

end RicciFlow.Gauge.CyclicSignatureDefect
