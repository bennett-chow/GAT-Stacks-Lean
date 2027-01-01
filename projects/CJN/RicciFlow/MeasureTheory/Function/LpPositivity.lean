/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The nonnegative cone in real L²

Testing against the negative part proves the self-duality characterization of
almost-everywhere nonnegativity.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology

namespace MeasureTheory.L2
variable {A : Type*} [MeasurableSpace A] {μ : Measure A}

/-- A real L² function pairing nonnegatively with every nonnegative L² function is nonnegative. -/
theorem ae_nonneg_of_inner_nonneg (f : Lp ℝ 2 μ)
    (hf : ∀ u : Lp ℝ 2 μ, (∀ᵐ x ∂μ, 0 ≤ u x) → 0 ≤ inner ℝ f u) :
    ∀ᵐ x ∂μ, 0 ≤ f x := by
  let v := Lp.negPart f
  have hv : ∀ᵐ x ∂μ, 0 ≤ v x :=
    (Lp.coeFn_negPart_eq_max f).mono fun x hx => hx ▸ le_max_right _ _
  have hinner : inner ℝ f v = -inner ℝ v v := by
    rw [L2.inner_def, L2.inner_def, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_negPart_eq_max f] with x hx
    change inner ℝ (f x) (v x) = -inner ℝ (v x) (v x)
    simp only [RCLike.inner_apply, conj_trivial]
    change Lp.negPart f x * f x = -(Lp.negPart f x * Lp.negPart f x)
    rw [hx]
    by_cases h : 0 ≤ f x
    · rw [max_eq_right (neg_nonpos.mpr h)]
      ring
    · rw [max_eq_left (le_of_lt (neg_pos.mpr (lt_of_not_ge h)))]
      ring
  have hn := hf v hv
  rw [hinner, real_inner_self_eq_norm_sq] at hn
  have hz : v = 0 := by
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg v]
  have hcoeff := Lp.coeFn_negPart_eq_max f
  change ∀ᵐ x ∂μ, v x = max (-f x) 0 at hcoeff
  rw [hz] at hcoeff
  filter_upwards [hcoeff, Lp.coeFn_zero ℝ 2 μ] with x hx hzero
  rw [hzero] at hx
  exact neg_nonpos.mp (max_eq_right_iff.mp hx.symm)
end MeasureTheory.L2
