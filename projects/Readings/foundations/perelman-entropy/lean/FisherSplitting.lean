/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing the Fisher form at two ages

The heat equation supplies the score pairing, monotonicity of the integrated
gradient square and the spatial estimates in the accompanying written proof.
The geometric implication of strong splitting is external to this file.
-/

namespace RicciFlow.Bamler

open Set MeasureTheory
open scoped Interval InnerProductSpace

/-- The two terms in the loss when the old score is observed at a younger age. -/
-- BEGIN READER two_age_score_identity
theorem two_age_score_identity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p q : H) (b : ℝ) (h : ⟪p, q⟫_ℝ = b) :
    ‖q‖ ^ 2 - b = ‖p - q‖ ^ 2 + (b - ‖p‖ ^ 2) := by
  rw [norm_sub_sq_real, h]
  ring
-- END READER two_age_score_identity

/-- Convert a relative bound for the younger score into retained energy. -/
-- BEGIN READER score_retained_energy
theorem score_retained_energy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p q : H) (d : ℝ) (h : ⟪p, q⟫_ℝ = 1) (hd : 0 ≤ 1 - d)
    (hq : (1 - d) * ‖q‖ ^ 2 ≤ 1) : 1 - d ≤ ‖p‖ ^ 2 := by
  have hp : 1 ≤ ‖p‖ * ‖q‖ := h ▸ real_inner_le_norm p q
  have hs : 1 ≤ ‖p‖ ^ 2 * ‖q‖ ^ 2 := by
    rw [← mul_pow]
    nlinarith [sq_nonneg (‖p‖ * ‖q‖ - 1)]
  nlinarith only [mul_le_mul_of_nonneg_left hs hd, mul_le_mul_of_nonneg_left hq (sq_nonneg ‖p‖)]
-- END READER score_retained_energy

/-- Two averages control both the first absolute moment and the weighted variation. -/
-- BEGIN READER two_age_energy_bounds
theorem two_age_energy_bounds (h v : ℝ → ℝ) (d : ℝ)
    (hc : ContinuousOn h (Icc 0 2)) (hm : MonotoneOn h (Icc 0 2))
    (hv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt h (v x) x)
    (hi : IntervalIntegrable (fun x => x * v x) volume 0 1)
    (ha : 1 - d ≤ ∫ x in (0 : ℝ)..1, h x)
    (hb : (∫ x in (0 : ℝ)..2, h x) = 2) :
    (∫ x in (0 : ℝ)..1, |h x - 1|) ≤ 3 * d ∧
    (∫ x in (0 : ℝ)..1, x * v x) ≤ 2 * d := by
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have c₁ := hc.mono (Icc_subset_Icc le_rfl h12)
  have c₂ := hc.mono (Icc_subset_Icc zero_le_one le_rfl)
  have i₁ := c₁.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have i₂ := c₂.intervalIntegrable_of_Icc (μ := volume) h12
  have hi₁ : IntervalIntegrable (fun _ : ℝ => h 1) volume 0 1 := intervalIntegrable_const
  have hi₂ : IntervalIntegrable (fun _ : ℝ => h 1) volume 1 2 := intervalIntegrable_const
  have at₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨zero_le_one, h12⟩
  have left := intervalIntegral.integral_mono_on zero_le_one i₁ hi₁
    (fun x hx => hm ⟨hx.1, hx.2.trans h12⟩ at₁ hx.2)
  have right := intervalIntegral.integral_mono_on h12 hi₂ i₂
    (fun x hx => hm at₁ ⟨zero_le_one.trans hx.1, hx.2⟩ hx.1)
  norm_num [intervalIntegral.integral_const] at left right
  rw [← intervalIntegral.integral_add_adjacent_intervals i₁ i₂] at hb
  have hu : h 1 ≤ 1 + d := by linarith
  have hl : 1 - d ≤ h 1 := ha.trans left
  constructor
  · have ia := (c₁.sub (continuousOn_const (c := (1 : ℝ)))).abs.intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
    have ib : IntervalIntegrable (fun _ : ℝ => 1 + 2 * d) volume 0 1 := intervalIntegrable_const
    have m := intervalIntegral.integral_mono_on zero_le_one ia (ib.sub i₁) (by
      intro x hx
      change |h x - 1| ≤ 1 + 2 * d - h x
      have hh : h x ≤ h 1 := hm ⟨hx.1, hx.2.trans h12⟩ at₁ hx.2
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [intervalIntegral.integral_sub ib i₁, intervalIntegral.integral_const] at m
    norm_num at m
    linarith
  · have prod : ∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun y => y * h y) (h x + x * v x) x := by
      intro x hx
      have hh := (hasDerivAt_id' x).mul (hv x hx)
      rw [one_mul] at hh
      exact hh
    have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      zero_le_one (continuousOn_id.mul c₁) prod (i₁.add hi)
    rw [intervalIntegral.integral_add i₁ hi] at ft
    change (∫ x in (0 : ℝ)..1, h x) + (∫ x in (0 : ℝ)..1, x * v x) = 1 * h 1 - 0 * h 0 at ft
    linarith
-- END READER two_age_energy_bounds


/-- The Gram error budget at the squared relative scale used in strong splitting. -/
-- BEGIN READER fisher_gram_budget
theorem fisher_gram_budget (ε a b d : ℝ) (hε : 0 ≤ ε) (he : ε ≤ 1)
    (ha : a ^ 2 ≤ 8 * d) (hb : b ≤ 3 * d) (hd : d ≤ ε ^ 4 / 16) :
    a + b ≤ ε ^ 2 := by
  have h₁ : a ≤ 3 * ε ^ 2 / 4 := by
    by_contra! h
    have hp : 0 ≤ 3 * ε ^ 2 / 4 := by positivity
    nlinarith only [ha, hd, pow_nonneg hε 4, mul_pos (sub_pos.mpr h) (hp.trans_lt h),
      mul_nonneg (sub_nonneg.mpr h.le) hp]
  have h₂ : ε ^ 4 ≤ ε ^ 2 := pow_le_pow_of_le_one hε he (by decide)
  linarith [sq_nonneg ε]
-- END READER fisher_gram_budget

/-- Each relative eigenvalue is controlled by the full restricted determinant. -/
-- BEGIN READER relative_product_bound
theorem relative_product_bound {ι : Type*} [Fintype ι] (f : ι → ℝ) (q : ℝ)
    (hf : ∀ i, 1 ≤ f i) (hq : 0 ≤ q) (hprod : q * ∏ i, f i ≤ 1) (i : ι) :
    q * f i ≤ 1 := by
  classical
  have h : 1 ≤ ∏ j ∈ Finset.univ.erase i, f j :=
    Finset.one_le_prod₀ (fun j _ => hf j)
  apply le_trans _ hprod
  apply mul_le_mul_of_nonneg_left _ hq
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
  exact le_mul_of_one_le_right (zero_le_one.trans (hf i)) h
-- END READER relative_product_bound

/-- Count a loss at every scale lacking the specified splitting. -/
-- BEGIN READER dyadic_fisher_count
theorem dyadic_fisher_count (D : ℕ → ℝ) (miss : ℕ → Prop) [DecidablePred miss]
    (q : ℝ) (hq : 0 ≤ q) (n : ℕ)
    (hm : ∀ i < n, D i ≤ D (i + 1))
    (hl : ∀ i < n, miss i → D i ≤ q * D (i + 1)) :
    D 0 ≤ q ^ ((Finset.range n).filter miss).card * D n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun i hi => hm i (Nat.lt_succ_of_lt hi))
      (fun i hi => hl i (Nat.lt_succ_of_lt hi))
    have hp : 0 ≤ q ^ ((Finset.range n).filter miss).card := pow_nonneg hq _
    rw [Finset.range_add_one, Finset.filter_insert]
    split
    next hn =>
      rw [Finset.card_insert_of_notMem (by simp), pow_succ, mul_assoc]
      exact h.trans (mul_le_mul_of_nonneg_left (hl n (Nat.lt_succ_self _) hn) hp)
    next => exact h.trans (mul_le_mul_of_nonneg_left (hm n (Nat.lt_succ_self _)) hp)
-- END READER dyadic_fisher_count

end RicciFlow.Bamler
