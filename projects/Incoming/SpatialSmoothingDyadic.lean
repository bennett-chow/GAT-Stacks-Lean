/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.NativeDyadicComparison

/-! # The spatial oscillation estimate with two-sided determinant errors

Adapted from Peng Lu's native dyadic comparison. At a contact, the
reference determinant may be as large as three halves of its target
and the auxiliary determinant as small as one half. The resulting
factor three enters the initial constant only once.
-/

open Set MeasureTheory DifferentialGeometry.ComplexDifferential

namespace MMPCheck

open private dyadic_majorant_exists weight_bound at_contact compactInt from
  RicciFlow.Analysis.Complex.NativeDyadicComparison

/-- The approximate solve gives a new potential for each old weight.
Its contact point may depend on the scale. -/
theorem spatial_dyadic_comparison
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (n m : ℕ) (p q K C A : ℝ) (F W : X → ℝ) (P : (X → ℝ) → Prop)
    (hm : 0 < m) (hmn : 2 * n ≤ m) (hpq : p.HolderConjugate q)
    (hK : 0 ≤ K) (ha : 0 ≤ A) (hA : 3 * (1 + K * C) ≤ A ^ m)
    (hf : Continuous F) (hf' : ∀ x, 0 < F x) (hmass : (∫ x, F x ∂μ) = 1)
    (hn : (∫ x, F x ^ p ∂μ) ^ (1 / p) ≤ K) (hw : P W)
    (hP : ∀ Y, P Y → Continuous Y ∧ (∀ x, 0 ≤ Y x) ∧
      (∫ x, Y x ^ ((m : ℝ) * q) ∂μ) ^ (1 / q) ≤ C)
    (contact : ∀ Y, P Y → ∃ Y', P Y' ∧ ∀ c : ℝ, 1 ≤ c → ∃ y,
      1 + Y y ^ m ≤ c ^ n * (3 * ∫ x, F x * (1 + Y x ^ m) ∂μ) ∧
      ∀ x, c * W x - Y' x ≤ c * W y) :
    ∀ x, W x ≤ 4 * A := by
  have bound (Y) (hy : P Y) : (∫ x, F x * (1 + Y x ^ m) ∂μ) ≤ 1 + K * C :=
    weight_bound μ hpq hK hf hf' hmass hn (hP Y hy).1 (hP Y hy).2.1 (hP Y hy).2.2
  have major : ∀ j : ℕ, ∃ Y : X → ℝ, P Y ∧
      ∀ x, (4 : ℝ) ^ j * W x ≤ 4 * A * (4 ^ j - 2 ^ j) + Y x := by
    apply dyadic_majorant_exists P W A hw
    intro j Y hy
    obtain ⟨Y', hy', hc⟩ := contact Y hy
    obtain ⟨y, hyc, he⟩ := hc (4 ^ (j + 1)) (one_le_pow₀ (by norm_num))
    have hz := (mul_le_mul_of_nonneg_left (bound Y hy) (by norm_num : (0 : ℝ) ≤ 3)).trans hA
    exact ⟨Y', y, hy', at_contact hm hmn ha ((hP Y hy).2.1 y) hz hyc, he⟩
  let D := fun x => F x * max (W x - 4 * A) 0
  have hd : Continuous D := hf.mul (((hP W hw).1.sub continuous_const).max continuous_const)
  have hdp : 0 ≤ D := fun x => mul_nonneg (hf' x).le (le_max_right _ _)
  have hbound (j : ℕ) : 4 ^ j * (∫ x, D x ∂μ) ≤ 1 + K * C := by
    obtain ⟨Y, hy, he⟩ := major j
    obtain ⟨hc, hpos, _⟩ := hP Y hy
    rw [← integral_const_mul]
    apply le_trans _ (bound Y hy)
    have hi : Integrable (fun x => F x * (1 + Y x ^ m)) μ :=
      compactInt (hf.mul (continuous_const.add (hc.pow m)))
    apply integral_mono ((compactInt hd).const_mul _) hi
    intro x
    dsimp only [D]
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (hf' x).le
    have hY : Y x ≤ 1 + Y x ^ m := by
      rcases le_total (Y x) 1 with h | h
      · exact h.trans (le_add_of_nonneg_right (pow_nonneg (hpos x) m))
      exact (le_self_pow₀ h hm.ne').trans (le_add_of_nonneg_left zero_le_one)
    refine le_trans ?_ hY
    rcases le_total (W x) (4 * A) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), mul_zero]
      exact hpos x
    rw [max_eq_left (sub_nonneg.mpr h)]
    have hp : 0 ≤ 4 * A * 2 ^ j := by positivity
    linarith only [he x, hp]
  have hz : (∫ x, D x ∂μ) = 0 := by
    refine le_antisymm (le_of_not_gt fun h => ?_) (integral_nonneg hdp)
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((1 + K * C) / ∫ x, D x ∂μ)
      (show (1 : ℝ) < 4 by norm_num)
    exact (hbound j).not_gt ((div_lt_iff₀ h).mp hj)
  have zero := Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg hdp (compactInt hd)).mp hz)
    hd continuous_const
  intro x
  apply sub_nonpos.mp
  have hx : F x * max (W x - 4 * A) 0 = 0 := congrFun zero x
  exact (le_max_left _ _).trans ((mul_eq_zero.mp hx).resolve_left (hf' x).ne').le

end MMPCheck
