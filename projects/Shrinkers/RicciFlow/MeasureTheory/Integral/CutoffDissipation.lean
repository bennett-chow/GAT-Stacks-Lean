/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.CutoffRecovery
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Recovering global dissipation from compact cutoff balances

This measure-theoretic passage derives integrability before taking the limit
in the balance. It consumes the actual localized balance and a parameterized
Young bound on its signed error. Geometric producers are separate.
-/

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology
namespace MeasureTheory
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Local balances with square-cutoff errors give an integrable dissipation
density and the exact limiting balance. First use absorption parameter one to
obtain a uniform bound; after Fatou, use parameter `(n+1)⁻¹` to kill the error.
The endpoint sequences need only converge; no sign or monotonicity is assumed. -/
theorem integrable_dissipation_and_balance_of_cutoff_errors
    {H q : α → ℝ} {χ r : ℕ → α → ℝ} {A B : ℕ → ℝ} {a b C D : ℝ}
    (hH0 : ∀ᵐ x ∂μ, 0 ≤ H x) (hq0 : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hq : Integrable q μ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hχ : ∀ n, ∀ᵐ x ∂μ, χ n x ∈ Icc (0 : ℝ) 1)
    (hχlim : ∀ᵐ x ∂μ, Tendsto (fun n => χ n x) atTop (𝓝 1))
    (hHi : ∀ n, Integrable (fun x => χ n x * H x) μ)
    (hri : ∀ n, Integrable (r n) μ)
    (herr : ∀ n, ∀ ε : ℝ, 0 < ε → ∀ᵐ x ∂μ,
      |r n x| ≤ ε * (χ n x * H x) +
        (C / ((n : ℝ) + 1) ^ 2 / ε + D / ((n : ℝ) + 1) ^ 2) * q x)
    (hA : Tendsto A atTop (𝓝 a)) (hB : Tendsto B atTop (𝓝 b))
    (hbalance : ∀ n, B n + 2 * (∫ x, χ n x * H x ∂μ) = A n + ∫ x, r n x ∂μ) :
    Integrable H μ ∧ b + 2 * (∫ x, H x ∂μ) = a := by
  let Q := ∫ x, q x ∂μ
  have hQ : 0 ≤ Q := integral_nonneg_of_ae hq0
  have herror (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
      |∫ x, r n x ∂μ| ≤ ε * (∫ x, χ n x * H x ∂μ) +
        (C / ((n : ℝ) + 1) ^ 2 / ε + D / ((n : ℝ) + 1) ^ 2) * Q := by
    have hi := integral_mono_ae (hri n).abs
      (((hHi n).const_mul ε).add (hq.const_mul _)) (herr n ε hε)
    simp only [Pi.add_apply] at hi
    rw [integral_add ((hHi n).const_mul ε) (hq.const_mul _),
      integral_const_mul, integral_const_mul] at hi
    exact abs_integral_le_integral_abs.trans hi
  obtain ⟨L, hL⟩ := (hA.sub hB).bddAbove_range
  have hlocal (n : ℕ) : (∫ x, χ n x * H x ∂μ) ≤ L + (C + D) * Q := by
    have hn : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hc := div_le_self hC hn
    have hd := div_le_self hD hn
    have hh := herror n (ε := 1) (by norm_num)
    simp only [one_mul, div_one] at hh
    have hb := hbalance n
    have hln : A n - B n ≤ L := hL (mem_range_self n)
    have he := le_abs_self (∫ x, r n x ∂μ)
    have hcoef := mul_le_mul_of_nonneg_right (add_le_add hc hd) hQ
    linarith only [hh, hb, hln, he, hcoef]
  obtain ⟨hHiGlobal, _, hHlim⟩ :=
    integrable_and_tendsto_integral_of_bounded_cutoff_integrals hH0 hχ hχlim hHi hlocal
  have hcutle (n : ℕ) : (∫ x, χ n x * H x ∂μ) ≤ ∫ x, H x ∂μ := by
    apply integral_mono_ae (hHi n) hHiGlobal
    filter_upwards [hχ n, hH0] with x hx hh
    exact mul_le_of_le_one_left hh hx.2
  have herlim : Tendsto (fun n => ∫ x, r n x ∂μ) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      exact tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    have hmajor : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * (∫ x, H x ∂μ) +
        (C * ((n : ℝ) + 1)⁻¹ + D * (((n : ℝ) + 1)⁻¹) ^ 2) * Q) atTop (𝓝 0) := by
      simpa only [zero_mul, mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] using
        (hinv.mul_const (∫ x, H x ∂μ)).add (((hinv.const_mul C).add
          ((hinv.pow 2).const_mul D)).mul_const Q)
    apply squeeze_zero_norm _ hmajor
    intro n
    rw [Real.norm_eq_abs]
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hh := (herror n (inv_pos.mpr hn)).trans (add_le_add
      (mul_le_mul_of_nonneg_left (hcutle n) (inv_pos.mpr hn).le) le_rfl)
    convert hh using 1
    field_simp
  have hl := hB.add (hHlim.const_mul 2)
  have hr := hA.add herlim
  have heq : (fun n => B n + 2 * (∫ x, χ n x * H x ∂μ)) =
      (fun n => A n + ∫ x, r n x ∂μ) := funext hbalance
  rw [heq] at hl
  exact ⟨hHiGlobal, by simpa only [add_zero] using tendsto_nhds_unique hl hr⟩
end MeasureTheory
