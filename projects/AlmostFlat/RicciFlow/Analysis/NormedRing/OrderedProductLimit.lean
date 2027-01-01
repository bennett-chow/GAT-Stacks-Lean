/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.SpecificLimits.RelativeIncrements
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Topology.Algebra.Group.Units

/-! # Invertible limits of ordered products of small gauge changes

Successive factors multiply on the left. Their inverses therefore multiply
on the right. Both sequences converge from summability of the original
changes; the two limiting inverse identities are proved by continuity of
multiplication. No commutativity or prior inverse bound is assumed.
-/

noncomputable section
open Filter
open scoped Topology
namespace Units
variable {R : Type*} [NormedRing R]

private theorem inverse_change_bound (u : Rˣ) (hu : ‖(u : R) - 1‖ ≤ 1 / 2) :
    ‖(↑u⁻¹ : R) - 1‖ ≤ (2 * ‖(1 : R)‖) * ‖(u : R) - 1‖ := by
  have heq : (↑u⁻¹ : R) - 1 = -(((u : R) - 1) * ↑u⁻¹) := by
    rw [sub_mul, Units.mul_inv, one_mul, neg_sub]
  have hsub : ‖(↑u⁻¹ : R) - 1‖ ≤ ‖(u : R) - 1‖ * ‖(↑u⁻¹ : R)‖ := by
    rw [heq, norm_neg]
    exact norm_mul_le _ _
  have htriangle : ‖(↑u⁻¹ : R)‖ ≤ ‖(↑u⁻¹ : R) - 1‖ + ‖(1 : R)‖ := by
    simpa only [sub_add_cancel] using norm_add_le ((↑u⁻¹ : R) - 1) (1 : R)
  have hinv : ‖(↑u⁻¹ : R)‖ ≤ 2 * ‖(1 : R)‖ := by
    nlinarith [norm_nonneg (↑u⁻¹ : R)]
  exact hsub.trans ((mul_le_mul_of_nonneg_left hinv (norm_nonneg _)).trans_eq
    (mul_comm _ _))

/-- An actual ordered product of units with summably small changes converges
to a unit, and its actual inverses converge to that unit's inverse. The
exponential bounds use the original norm; `‖1‖` is retained to include normed
rings without a normalized identity and the zero ring. -/
theorem exists_unit_limit_of_summable_left_changes [CompleteSpace R]
    (u F : ℕ → Rˣ) (hF : ∀ n, F (n + 1) = u n * F n)
    (hsmall : ∀ n, ‖(u n : R) - 1‖ ≤ 1 / 2)
    (hsum : Summable fun n => ‖(u n : R) - 1‖) :
    ∃ z : Rˣ,
      Tendsto (fun n => (F n : R)) atTop (𝓝 (z : R)) ∧
      Tendsto (fun n => (↑(F n)⁻¹ : R)) atTop (𝓝 (↑z⁻¹ : R)) ∧
      ‖(z : R)‖ ≤ Real.exp (∑' n, ‖(u n : R) - 1‖) * ‖(F 0 : R)‖ ∧
      ‖(↑z⁻¹ : R)‖ ≤
        Real.exp ((2 * ‖(1 : R)‖) * ∑' n, ‖(u n : R) - 1‖) * ‖(↑(F 0)⁻¹ : R)‖ ∧
      ∀ n, ‖(F n : R) - z‖ ≤
        (Real.exp (∑' i, ‖(u i : R) - 1‖) * ‖(F 0 : R)‖) *
          ∑' k, ‖(u (n + k) : R) - 1‖ := by
  have hinc (n : ℕ) : ‖(F (n + 1) : R) - F n‖ ≤
      ‖(u n : R) - 1‖ * ‖(F n : R)‖ := by
    rw [hF, Units.val_mul]
    have heq : (u n : R) * F n - F n = ((u n : R) - 1) * F n := by
      rw [sub_mul, one_mul]
    rw [heq]
    exact norm_mul_le _ _
  have hinv (n : ℕ) : ‖(↑(F (n + 1))⁻¹ : R) - ↑(F n)⁻¹‖ ≤
      ((2 * ‖(1 : R)‖) * ‖(u n : R) - 1‖) * ‖(↑(F n)⁻¹ : R)‖ := by
    rw [hF, mul_inv_rev, Units.val_mul]
    have heq : (↑(F n)⁻¹ : R) * ↑(u n)⁻¹ - ↑(F n)⁻¹ =
        (↑(F n)⁻¹ : R) * ((↑(u n)⁻¹ : R) - 1) := by rw [mul_sub, mul_one]
    rw [heq]
    exact (norm_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_left (inverse_change_bound (u n) (hsmall n))
        (norm_nonneg _)).trans_eq (mul_comm _ _))
  obtain ⟨x, hx, hxb, htail⟩ := exists_limit_of_summable_relative_increments
    (x := fun n => (F n : R))
    (fun n => norm_nonneg ((u n : R) - 1)) hsum hinc
  obtain ⟨y, hy, hyb, _⟩ := exists_limit_of_summable_relative_increments
    (x := fun n => (↑(F n)⁻¹ : R))
    (fun n => mul_nonneg (by positivity) (norm_nonneg ((u n : R) - 1)))
    (hsum.mul_left (2 * ‖(1 : R)‖)) hinv
  have hxy : x * y = 1 := tendsto_nhds_unique (hx.mul hy) (by
    simpa only [Units.mul_inv] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : R)) atTop (𝓝 1)))
  have hyx : y * x = 1 := tendsto_nhds_unique (hy.mul hx) (by
    simpa only [Units.inv_mul] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : R)) atTop (𝓝 1)))
  refine ⟨⟨x, y, hxy, hyx⟩, hx, hy, hxb, ?_, htail⟩
  change ‖y‖ ≤ _
  simpa only [tsum_mul_left] using hyb

end Units
