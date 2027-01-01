/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One contact per scale and the oscillation bound -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace DifferentialGeometry.ComplexDifferential

/-- W and Y are negatives of normalized potentials. Only the new
potential is chosen at a step. The density F stays fixed. -/
def nativeDyadicComparisonContract {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∀ (n m : ℕ) (p q K C A : ℝ) (F W : X → ℝ) (P : (X → ℝ) → Prop),
    0 < m → 2 * n ≤ m → p.HolderConjugate q → 0 ≤ K → 0 ≤ A →
    1 + K * C ≤ A ^ m → Continuous F → (∀ x, 0 < F x) → (∫ x, F x ∂μ) = 1 →
    (∫ x, F x ^ p ∂μ) ^ (1 / p) ≤ K →
    P W → (∀ Y, P Y → Continuous Y ∧ (∀ x, 0 ≤ Y x) ∧
      (∫ x, Y x ^ ((m : ℝ) * q) ∂μ) ^ (1 / q) ≤ C) →
    (∀ Y, P Y → ∃ Y', P Y' ∧ ∀ c : ℝ, 1 ≤ c → ∃ y,
      1 + Y y ^ m ≤ c ^ n * ∫ x, F x * (1 + Y x ^ m) ∂μ ∧
      ∀ x, c * W x - Y' x ≤ c * W y) →
    ∀ x, W x ≤ 4 * A

private theorem dyadic_majorant_exists {X : Type*} (P : (X → ℝ) → Prop)
    (W : X → ℝ) (A : ℝ) (h0 : P W)
    (hstep : ∀ (j : ℕ) (Y : X → ℝ), P Y →
      ∃ (Y' : X → ℝ) (y : X), P Y' ∧
        Y y ≤ (2 : ℝ) ^ (j + 1) * A ∧
        ∀ x, (4 : ℝ) ^ (j + 1) * W x - Y' x ≤ (4 : ℝ) ^ (j + 1) * W y) :
    ∀ j : ℕ, ∃ Y : X → ℝ, P Y ∧
      ∀ x, (4 : ℝ) ^ j * W x ≤ 4 * A * (4 ^ j - 2 ^ j) + Y x := by
  intro j
  induction j with
  | zero =>
    refine ⟨W, h0, ?_⟩
    intro x
    simp
  | succ j ih =>
    obtain ⟨Y, hY, hbound⟩ := ih
    obtain ⟨Y', y, hY', hy, hc⟩ := hstep j Y hY
    refine ⟨Y', hY', ?_⟩
    intro x
    have hm : (4 : ℝ) ^ j * W y ≤
        4 * A * (4 ^ j - 2 ^ j) + 2 ^ (j + 1) * A :=
      (hbound y).trans (add_le_add le_rfl hy)
    calc
      (4 : ℝ) ^ (j + 1) * W x
          ≤ 4 ^ (j + 1) * W y + Y' x := sub_le_iff_le_add.mp (hc x)
      _ = 4 * (4 ^ j * W y) + Y' x := by rw [pow_succ]; ring
      _ ≤ 4 * (4 * A * (4 ^ j - 2 ^ j) + 2 ^ (j + 1) * A) + Y' x :=
        add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num)) le_rfl
      _ = 4 * A * (4 ^ (j + 1) - 2 ^ (j + 1)) + Y' x := by
        simp only [pow_succ]
        ring

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
variable [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma compactInt {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
    (h : Continuous f) : Integrable f μ :=
  memLp_one_iff_integrable.mp
    (h.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

private lemma weight_bound (μ : Measure X) [IsFiniteMeasure μ]
    {m : ℕ} {p q K C : ℝ} {F Y : X → ℝ}
    (hpq : p.HolderConjugate q) (hK : 0 ≤ K)
    (hf : Continuous F) (hf' : ∀ x, 0 < F x) (hmass : (∫ x, F x ∂μ) = 1)
    (hn : (∫ x, F x ^ p ∂μ) ^ (1 / p) ≤ K)
    (hy : Continuous Y) (hy' : ∀ x, 0 ≤ Y x)
    (hc : (∫ x, Y x ^ ((m : ℝ) * q) ∂μ) ^ (1 / q) ≤ C) :
    (∫ x, F x * (1 + Y x ^ m) ∂μ) ≤ 1 + K * C := by
  have hpow : Continuous (fun x => Y x ^ m) := hy.pow m
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (f := F) (g := fun x => Y x ^ m)
    hpq (ae_of_all _ fun x => (hf' x).le) (ae_of_all _ fun x => pow_nonneg (hy' x) m)
    (hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hpow.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hq : (∫ x, (Y x ^ m) ^ q ∂μ) ^ (1 / q) ≤ C := by
    simpa only [Real.rpow_natCast_mul (hy' _) m q] using hc
  have hq0 : 0 ≤ (∫ x, (Y x ^ m) ^ q ∂μ) ^ (1 / q) :=
    Real.rpow_nonneg (integral_nonneg fun x =>
      Real.rpow_nonneg (pow_nonneg (hy' x) m) q) _
  simp only [mul_add, mul_one]
  have hi : Integrable (fun x => F x * Y x ^ m) μ := compactInt (hf.mul hpow)
  rw [integral_add (compactInt hf) hi, hmass]
  exact add_le_add le_rfl (hH.trans (mul_le_mul hn hq hq0 hK))

private lemma at_contact {m n j : ℕ} {A Y Z : ℝ}
    (hm : 0 < m) (hmn : 2 * n ≤ m) (ha : 0 ≤ A) (hy : 0 ≤ Y) (hz : Z ≤ A ^ m)
    (h : 1 + Y ^ m ≤ (4 ^ (j + 1) : ℝ) ^ n * Z) :
    Y ≤ 2 ^ (j + 1) * A := by
  have ht : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ (by norm_num)
  apply (pow_le_pow_iff_left₀ hy (mul_nonneg (zero_le_one.trans ht) ha) hm.ne').mp
  have he : ((4 : ℝ) ^ (j + 1)) ^ n = (2 ^ (j + 1) : ℝ) ^ (2 * n) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    simp only [← pow_mul]
    ring
  rw [mul_pow]
  exact (le_add_of_nonneg_left zero_le_one).trans (h.trans
    ((mul_le_mul_of_nonneg_left hz (by positivity)).trans
      (mul_le_mul_of_nonneg_right (he.le.trans (pow_le_pow_right₀ ht hmn)) (pow_nonneg ha m))))

/-- Integrating against F controls the error by the very same
normalization bound. No auxiliary first moment is required. -/
theorem native_dyadic_comparison (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    nativeDyadicComparisonContract μ := by
  intro n m p q K C A F W P hm hmn hpq hK ha hA hf hf' hmass hn hw hP hcontact
  have hZ (Y) (hy : P Y) : (∫ x, F x * (1 + Y x ^ m) ∂μ) ≤ A ^ m :=
    (weight_bound μ hpq hK hf hf' hmass hn
      (hP Y hy).1 (hP Y hy).2.1 (hP Y hy).2.2).trans hA
  have major : ∀ j : ℕ, ∃ Y : X → ℝ, P Y ∧
      ∀ x, (4 : ℝ) ^ j * W x ≤ 4 * A * (4 ^ j - 2 ^ j) + Y x := by
    apply dyadic_majorant_exists P W A hw
    intro j Y hy
    obtain ⟨Y', hy', hc⟩ := hcontact Y hy
    obtain ⟨y, hyc, he⟩ := hc (4 ^ (j + 1)) (one_le_pow₀ (by norm_num))
    exact ⟨Y', y, hy', at_contact hm hmn ha ((hP Y hy).2.1 y) (hZ Y hy) hyc, he⟩
  let D := fun x => F x * max (W x - 4 * A) 0
  have hd : Continuous D := hf.mul (((hP W hw).1.sub continuous_const).max continuous_const)
  have hdp : 0 ≤ D := fun x => mul_nonneg (hf' x).le (le_max_right _ _)
  have hbound (j : ℕ) : 4 ^ j * (∫ x, D x ∂μ) ≤ A ^ m := by
    obtain ⟨Y, hy, he⟩ := major j
    obtain ⟨hc, hpos, _⟩ := hP Y hy
    rw [← integral_const_mul]
    apply le_trans _ (hZ Y hy)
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
      · exact (le_self_pow₀ h hm.ne').trans (le_add_of_nonneg_left zero_le_one)
    refine le_trans ?_ hY
    rcases le_total (W x) (4 * A) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), mul_zero]
      exact hpos x
    rw [max_eq_left (sub_nonneg.mpr h)]
    have hp : 0 ≤ 4 * A * 2 ^ j := by positivity
    linarith only [he x, hp]
  have hz : (∫ x, D x ∂μ) = 0 := by
    refine le_antisymm (le_of_not_gt fun h => ?_) (integral_nonneg hdp)
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (A ^ m / ∫ x, D x ∂μ)
      (show (1 : ℝ) < 4 by norm_num)
    exact (hbound j).not_gt ((div_lt_iff₀ h).mp hj)
  have hz' := Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg hdp (compactInt hd)).mp hz)
    hd continuous_const
  intro x
  apply sub_nonpos.mp
  have hx : F x * max (W x - 4 * A) 0 = 0 := congrFun hz' x
  exact (le_max_left _ _).trans ((mul_eq_zero.mp hx).resolve_left (hf' x).ne').le

end DifferentialGeometry.ComplexDifferential
end
