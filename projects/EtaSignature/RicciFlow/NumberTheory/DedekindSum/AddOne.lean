/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.NumberTheory.DedekindSum.Basic

/-! # A divisible-parameter rational Dedekind identity

The existing sawtooth sum is evaluated at `m + 1` modulo `k * m` when `k ∣ m`.
The direct finite proof uses unit reindexing, an exact residue-class wrap count,
and the first two polynomial moments. No reciprocity theorem is assumed.
-/

namespace DedekindSum

/-- Polarization and unit reindexing, with no eta hypotheses. -/
theorem dedekindSumRat_square_difference (p : ℕ) [NeZero p] (q r : ℤ)
    (hqr : (q : ZMod p) * (r : ZMod p) = 1) :
    dedekindSumRat q p = dedekindSumRat 1 p -
      (1 / 2 : ℚ) * ∑ j : ZMod p,
        (residueSawtooth p ((q : ZMod p) * j) - residueSawtooth p j) ^ 2 := by
  have hs := Equiv.sum_comp
    (Units.mulLeft (Units.mkOfMulEqOne (q : ZMod p) (r : ZMod p) hqr))
    (fun j => residueSawtooth p j ^ 2)
  change (∑ j : ZMod p, residueSawtooth p ((q : ZMod p) * j) ^ 2) = _ at hs
  have hd : (∑ j : ZMod p,
      (residueSawtooth p ((q : ZMod p) * j) - residueSawtooth p j) ^ 2) =
      2 * (∑ j : ZMod p, residueSawtooth p j ^ 2) -
      2 * dedekindSumRat q p := by
    rw [dedekindSumRat_eq_sum]
    calc
      _ = ∑ j : ZMod p, (residueSawtooth p ((q : ZMod p) * j) ^ 2 +
          residueSawtooth p j ^ 2 -
          2 * (residueSawtooth p j * residueSawtooth p ((q : ZMod p) * j))) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hs, ← Finset.mul_sum]
        ring
  have h1 : dedekindSumRat 1 p = ∑ j : ZMod p, residueSawtooth p j ^ 2 := by
    simp only [dedekindSumRat_eq_sum, Int.cast_one, one_mul, pow_two]
  rw [hd, h1]
  ring

/-- Explicit ordinary interval reindexing into residue classes. -/
private theorem sum_blocks (k m : ℕ) (f : ℕ → ℚ) :
    ∑ j ∈ Finset.range (k * m), f j =
      ∑ u ∈ Finset.range m, ∑ b ∈ Finset.range k, f (k * u + b) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, ih]

/-- The canonical finite residue sum equals the ordinary interval sum. -/
private theorem sum_zmod_range (p : ℕ) [NeZero p] (f : ZMod p → ℚ) :
    ∑ j : ZMod p, f j = ∑ j ∈ Finset.range p, f (j : ZMod p) := by
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ p =>
      rw [← Fin.sum_univ_eq_sum_range (fun j => f (j : ZMod (p + 1))) (p + 1)]
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg f (ZMod.natCast_zmod_val j).symm

/-- Sawtooth translation with at most one wrap and no zero endpoint. -/
private theorem sawtooth_shift (p j c : ℕ) (hp : 0 < p) (hj0 : 0 < j)
    (hj : j < p) (hup : j + c < 2 * p) (hne : j + c ≠ p) :
    residueSawtooth p ((j + c : ℕ) : ZMod p) - residueSawtooth p (j : ZMod p) =
      (c : ℚ) / p - if p ≤ j + c then 1 else 0 := by
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  by_cases h : p ≤ j + c
  · have hr : j + c - p < p := by omega
    have hr0 : j + c - p ≠ 0 := by omega
    have he : ((j + c : ℕ) : ZMod p) = ((j + c - p : ℕ) : ZMod p) := by
      rw [Nat.cast_sub h, ZMod.natCast_self, sub_zero]
    rw [he, residueSawtooth_natCast p _ hr, residueSawtooth_natCast p _ hj,
      ite_eq_right hr0, ite_eq_right (by omega), ite_eq_left h, Nat.cast_sub h]
    push_cast
    field_simp
    ring
  · rw [residueSawtooth_natCast p _ (by omega), residueSawtooth_natCast p _ hj,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h]
    push_cast
    ring

/-- Exact residue-class sawtooth difference; b=0 includes the integral endpoint. -/
private theorem class_difference (k t u b : ℕ) (hk : 0 < k) (ht : 0 < t)
    (hu : u < k * t) (hb : b < k) :
    residueSawtooth (k * (k * t))
        (((k * t + 1 : ℕ) : ZMod (k * (k * t))) * (k * u + b : ℕ)) -
      residueSawtooth (k * (k * t)) (k * u + b : ℕ) =
      (b : ℚ) / k - if u < t * (k - b) then 0 else 1 := by
  have hm : 0 < k * t := Nat.mul_pos hk ht
  have hp : 0 < k * (k * t) := Nat.mul_pos hk hm
  have hz : (k : ZMod (k * (k * t))) * (k * t) = 0 := by
    exact_mod_cast ZMod.natCast_self (k * (k * t))
  have he : (((k * t + 1 : ℕ) : ZMod (k * (k * t))) * (k * u + b : ℕ)) =
      ((k * u + b + k * t * b : ℕ) : ZMod (k * (k * t))) := by
    push_cast
    calc
      _ = (k * u + b + k * t * b : ZMod (k * (k * t))) +
          (k * (k * t)) * u := by ring
      _ = _ := by rw [hz]; ring
  rw [he]
  by_cases hb0 : b = 0
  · subst b
    have hu' : u < t * k := by simpa only [Nat.mul_comm] using hu
    simp [hu']
  have hj : k * u + b < k * (k * t) := by
    have hmul := Nat.mul_le_mul_left k (Nat.succ_le_iff.mpr hu)
    nlinarith
  have hc : k * t * b < k * (k * t) := by
    have h := Nat.mul_lt_mul_of_pos_left hb hm
    nlinarith
  have hne : k * u + b + k * t * b ≠ k * (k * t) := by
    intro h
    exact hb0 (by
      simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hb]
        using congrArg (fun a => a % k) h)
  rw [sawtooth_shift _ _ _ hp (by omega) hj (by omega) hne]
  have hsplit : t * (k - b) + t * b = k * t := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hb.le, Nat.mul_comm]
  have hsplitk := congrArg (fun a => k * a) hsplit
  have hfrac : ((k * t * b : ℕ) : ℚ) / ((k * (k * t) : ℕ) : ℚ) = (b : ℚ) / k := by
    have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    have htq : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast
    field_simp
  rw [hfrac]
  by_cases h : u < t * (k - b)
  · have hmul := Nat.mul_le_mul_left k (Nat.succ_le_iff.mpr h)
    rw [ite_eq_right (by nlinarith), ite_eq_left h]
  · have hmul := Nat.mul_le_mul_left k (Nat.le_of_not_gt h)
    rw [ite_eq_left (by nlinarith), ite_eq_right h]

private theorem sum_linear (n : ℕ) :
    (∑ j ∈ Finset.range n, (j : ℚ)) = (n : ℚ) * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

private theorem sum_square (n : ℕ) :
    (∑ j ∈ Finset.range n, (j : ℚ) ^ 2) = (n : ℚ) * (n - 1) * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

private theorem sum_linear_complement (k : ℕ) :
    (∑ b ∈ Finset.range k, (b : ℚ) * ((k : ℚ) - b)) =
      (k : ℚ) * (k ^ 2 - 1) / 6 := by
  calc
    _ = (k : ℚ) * (∑ b ∈ Finset.range k, (b : ℚ)) -
        ∑ b ∈ Finset.range k, (b : ℚ) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := by rw [sum_linear, sum_square]; ring

private theorem conditional_square_sum (a b : ℕ) (x : ℚ) :
    (∑ u ∈ Finset.range (a + b), (x - if u < a then 0 else 1) ^ 2) =
      (a : ℚ) * x ^ 2 + (b : ℚ) * (x - 1) ^ 2 := by
  rw [Finset.sum_range_add]
  have h1 : (∑ u ∈ Finset.range a, (x - if u < a then 0 else 1) ^ 2) =
      ∑ _u ∈ Finset.range a, x ^ 2 := by
    apply Finset.sum_congr rfl
    intro u hu
    rw [ite_eq_left (Finset.mem_range.mp hu), sub_zero]
  have h2 : (∑ u ∈ Finset.range b, (x - if a + u < a then 0 else 1) ^ 2) =
      ∑ _u ∈ Finset.range b, (x - 1) ^ 2 := by
    apply Finset.sum_congr rfl
    intro u _
    rw [ite_eq_right (by omega)]
  rw [h1, h2]
  simp

private theorem class_square_sum (k t b : ℕ) (hk : 0 < k) (ht : 0 < t) (hb : b < k) :
    (∑ u ∈ Finset.range (k * t),
      (residueSawtooth (k * (k * t))
        (((k * t + 1 : ℕ) : ZMod (k * (k * t))) * (k * u + b : ℕ)) -
      residueSawtooth (k * (k * t)) (k * u + b : ℕ)) ^ 2) =
      (t : ℚ) / k * b * ((k : ℚ) - b) := by
  have he : (∑ u ∈ Finset.range (k * t),
      (residueSawtooth (k * (k * t))
        (((k * t + 1 : ℕ) : ZMod (k * (k * t))) * (k * u + b : ℕ)) -
      residueSawtooth (k * (k * t)) (k * u + b : ℕ)) ^ 2) =
      ∑ u ∈ Finset.range (k * t),
        ((b : ℚ) / k - if u < t * (k - b) then 0 else 1) ^ 2 := by
    apply Finset.sum_congr rfl
    intro u hu
    rw [class_difference k t u b hk ht (Finset.mem_range.mp hu) hb]
  have hsplit : t * (k - b) + t * b = k * t := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hb.le, Nat.mul_comm]
  rw [he, ← hsplit, conditional_square_sum]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hb.le]
  have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp
  ring

private theorem difference_square_sum (k t : ℕ) (hk : 0 < k) (ht : 0 < t) :
    letI : NeZero (k * (k * t)) := ⟨(Nat.mul_pos hk (Nat.mul_pos hk ht)).ne'⟩
    (∑ j : ZMod (k * (k * t)),
      (residueSawtooth (k * (k * t)) (((k * t + 1 : ℕ) : ZMod (k * (k * t))) * j) -
      residueSawtooth (k * (k * t)) j) ^ 2) =
      (t : ℚ) * ((k : ℚ) ^ 2 - 1) / 6 := by
  let : NeZero (k * (k * t)) := ⟨(Nat.mul_pos hk (Nat.mul_pos hk ht)).ne'⟩
  rw [sum_zmod_range, sum_blocks, Finset.sum_comm]
  calc
    _ = ∑ b ∈ Finset.range k, (t : ℚ) / k * b * ((k : ℚ) - b) := by
      apply Finset.sum_congr rfl
      intro b hb
      exact class_square_sum k t b hk ht (Finset.mem_range.mp hb)
    _ = (t : ℚ) / k * (∑ b ∈ Finset.range k, (b : ℚ) * ((k : ℚ) - b)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := by
      rw [sum_linear_complement]
      have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
      field_simp

/-- The parameter-one Dedekind formula, including modulus one. -/
theorem dedekindSumRat_one (p : ℕ) (hp : 0 < p) :
    dedekindSumRat 1 p = (p : ℚ) / 12 - 1 / 4 + 1 / (6 * p) := by
  let : NeZero p := ⟨hp.ne'⟩
  rw [dedekindSumRat_eq_sum, sum_zmod_range]
  simp only [Int.cast_one, one_mul, ← pow_two]
  have he : (∑ j ∈ Finset.range p, residueSawtooth p (j : ZMod p) ^ 2) =
      (∑ j ∈ Finset.range p, ((j : ℚ) / p - 1 / 2) ^ 2) - 1 / 4 := by
    have he' : (∑ j ∈ Finset.range p, residueSawtooth p (j : ZMod p) ^ 2) =
        ∑ j ∈ Finset.range p,
          (((j : ℚ) / p - 1 / 2) ^ 2 - if j = 0 then (1 / 4 : ℚ) else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [residueSawtooth_natCast p j (Finset.mem_range.mp hj)]
      by_cases h : j = 0
      · subst j; simp; ring
      · simp [h]
    rw [he', Finset.sum_sub_distrib]
    simp [hp]
  rw [he]
  have hexpand : (∑ j ∈ Finset.range p, ((j : ℚ) / p - 1 / 2) ^ 2) =
      (∑ j ∈ Finset.range p, (j : ℚ) ^ 2) / (p : ℚ) ^ 2 -
        (∑ j ∈ Finset.range p, (j : ℚ)) / p + (p : ℚ) / 4 := by
    simp only [div_eq_mul_inv]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    have hc : (p : ℚ) * 4⁻¹ = ∑ _j ∈ Finset.range p, (1 / 4 : ℚ) := by simp
    rw [hc, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hexpand, sum_square, sum_linear]
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp
  ring

private theorem dedekind_mul_add_one (k t : ℕ) (hk : 0 < k) (ht : 0 < t) :
    dedekindSumRat ((k * t : ℕ) + 1) (k * (k * t)) =
      ((k * t : ℕ) : ℚ) / (12 * k) - 1 / 4 + 1 / (6 * k * (k * t)) := by
  have hp : 0 < k * (k * t) := Nat.mul_pos hk (Nat.mul_pos hk ht)
  let : NeZero (k * (k * t)) := ⟨hp.ne'⟩
  have hqr : (((k * t : ℕ) + 1 : ℤ) : ZMod (k * (k * t))) *
      ((1 - (k * t : ℕ) : ℤ) : ZMod (k * (k * t))) = 1 := by
    have hz : (k : ZMod (k * (k * t))) * (k * t) = 0 := by
      exact_mod_cast ZMod.natCast_self (k * (k * t))
    push_cast
    calc
      _ = 1 - ((k * (k * t)) : ZMod (k * (k * t))) * t := by ring
      _ = 1 := by rw [hz]; ring
  have hd := dedekindSumRat_square_difference (k * (k * t)) ((k * t : ℕ) + 1) (1 - (k * t : ℕ)) hqr
  have hsum : (∑ j : ZMod (k * (k * t)),
      (residueSawtooth (k * (k * t))
          ((((k * t : ℕ) + 1 : ℤ) : ZMod (k * (k * t))) * j) -
        residueSawtooth (k * (k * t)) j) ^ 2) =
      (t : ℚ) * ((k : ℚ) ^ 2 - 1) / 6 := by
    simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one]
      using difference_square_sum k t hk ht
  rw [hd, hsum, dedekindSumRat_one _ hp]
  have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have htq : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  push_cast
  field_simp
  ring

/-- The general positive-divisible parameter identity, on the existing rational definition. -/
theorem dedekindSumRat_add_one_of_dvd (k m : ℕ) (hk : 0 < k) (hm : 0 < m) (hkm : k ∣ m) :
    dedekindSumRat ((m : ℤ) + 1) (k * m) =
      (m : ℚ) / (12 * k) - 1 / 4 + 1 / (6 * k * m) := by
  obtain ⟨t, rfl⟩ := hkm
  have ht : 0 < t := by nlinarith
  simpa only [Nat.cast_mul] using dedekind_mul_add_one k t hk ht

end DedekindSum
