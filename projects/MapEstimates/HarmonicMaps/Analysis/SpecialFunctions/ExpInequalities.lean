/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
# Exponential bounds for a relative error

A nonnegative quantity changing by a relative error at most one half admits
positive exponential bounds. This scalar estimate applies both to a local
trajectory step and to the final relative tail comparison.
-/
namespace Real

/-- An additive relative error at most one half gives two-sided exponential
bounds, including zero lengths and the boundary value of the error. -/
theorem exp_bounds_of_abs_sub_le_mul {l l' h : ℝ}
    (hl : 0 ≤ l) (hh : 0 ≤ h) (hhalf : h ≤ 1 / 2) (hstep : |l' - l| ≤ h * l) :
    Real.exp (-2 * h) * l ≤ l' ∧ l' ≤ Real.exp h * l := by
  have hx : 0 < 1 - h := by linarith
  have hlog : -2 * h ≤ Real.log (1 - h) := by
    calc
      -2 * h ≤ -h / (1 - h) := by
        apply (le_div_iff₀ hx).mpr
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hh (show 2 * h - 1 ≤ 0 by linarith)]
      _ = 1 - (1 - h)⁻¹ := by field_simp [hx.ne']; ring
      _ ≤ Real.log (1 - h) := Real.one_sub_inv_le_log_of_pos hx
  have hexp : Real.exp (-2 * h) ≤ 1 - h := (Real.le_log_iff_exp_le hx).mp hlog
  refine ⟨(mul_le_mul_of_nonneg_right hexp hl).trans ?_, ?_⟩
  · have hb := (abs_le.mp hstep).1
    nlinarith
  · have hb := (abs_le.mp hstep).2
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp h) hl
    nlinarith

end Real

namespace Real

/-- A weighted polynomial-exponential expression with an additive small
error is bounded by a linear prefactor and one explicit exponential rate.
The constant is fixed before the small parameter and error level. -/
theorem mul_one_add_pow_mul_exp_add_le
    (k : ℕ) {D C ω δ A : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C) (hω : 0 < ω)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hA : 0 ≤ A) :
    let H := (k : ℝ) * D + 4 * k * C
    let K := Real.exp H - 1 + ω⁻¹ + 2 * k * C
    ω * (1 + D * δ) ^ k * Real.exp (2 * k * C * (2 * δ + A / δ)) + δ ≤
      ω * (1 + K * δ) * Real.exp (K * A / δ) := by
  let H : ℝ := (k : ℝ) * D + 4 * k * C
  let K : ℝ := Real.exp H - 1 + ω⁻¹ + 2 * k * C
  change ω * (1 + D * δ) ^ k * Real.exp (2 * k * C * (2 * δ + A / δ)) + δ ≤
    ω * (1 + K * δ) * Real.exp (K * A / δ)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hj : 0 ≤ (2 : ℝ) * k * C := by positivity
  have hbase : 0 ≤ Real.exp H - 1 + ω⁻¹ :=
    add_nonneg (sub_nonneg.mpr (Real.one_le_exp hH)) (inv_nonneg.mpr hω.le)
  have hKbase : Real.exp H - 1 + ω⁻¹ ≤ K := by
    exact le_add_of_nonneg_right hj
  have hKj : (2 : ℝ) * k * C ≤ K := by
    exact le_add_of_nonneg_left hbase
  have hK : 0 ≤ K := hbase.trans hKbase
  have hpow : (1 + D * δ) ^ k ≤ Real.exp ((k : ℝ) * D * δ) := by
    calc
      (1 + D * δ) ^ k ≤ Real.exp (D * δ) ^ k :=
        pow_le_pow_left₀ (by positivity)
          (by simpa only [add_comm] using Real.add_one_le_exp (D * δ)) k
      _ = Real.exp ((k : ℝ) * D * δ) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
  have hchord : Real.exp (H * δ) ≤ 1 + (Real.exp H - 1) * δ := by
    calc
      Real.exp (H * δ) = Real.exp ((1 - δ) • (0 : ℝ) + δ • H) := by
        simp only [smul_eq_mul]
        congr 1
        ring
      _ ≤ (1 - δ) • Real.exp 0 + δ • Real.exp H :=
        convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (sub_nonneg.mpr hδ₁)
          hδ.le (by ring)
      _ = 1 + (Real.exp H - 1) * δ := by
        rw [Real.exp_zero]
        simp only [smul_eq_mul]
        ring
  have hZ : 0 ≤ (2 : ℝ) * k * C * A / δ :=
    div_nonneg (mul_nonneg hj hA) hδ.le
  have hexponent : (k : ℝ) * D * δ + 2 * k * C * (2 * δ + A / δ) =
      H * δ + 2 * k * C * A / δ := by
    dsimp only [H]
    ring
  have hweight : ω * (1 + (Real.exp H - 1 + ω⁻¹) * δ) =
      ω * (1 + (Real.exp H - 1) * δ) + δ := by
    calc
      ω * (1 + (Real.exp H - 1 + ω⁻¹) * δ) =
          ω * (1 + (Real.exp H - 1) * δ) + (ω * ω⁻¹) * δ := by ring
      _ = _ := by rw [mul_inv_cancel₀ hω.ne', one_mul]
  have hfront : 0 ≤ ω * (1 + K * δ) := by positivity
  have hrate : Real.exp (2 * k * C * A / δ) ≤ Real.exp (K * A / δ) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKj hA) hδ.le
  calc
    ω * (1 + D * δ) ^ k * Real.exp (2 * k * C * (2 * δ + A / δ)) + δ ≤
        ω * Real.exp ((k : ℝ) * D * δ) *
          Real.exp (2 * k * C * (2 * δ + A / δ)) + δ :=
      add_le_add_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow hω.le) (Real.exp_pos _).le) δ
    _ = ω * Real.exp (H * δ) * Real.exp (2 * k * C * A / δ) + δ := by
      rw [mul_assoc, ← Real.exp_add, hexponent, Real.exp_add]
      ring
    _ ≤ ω * (1 + (Real.exp H - 1) * δ) * Real.exp (2 * k * C * A / δ) + δ :=
      add_le_add_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hchord hω.le) (Real.exp_pos _).le) δ
    _ ≤ ω * (1 + (Real.exp H - 1) * δ) * Real.exp (2 * k * C * A / δ) +
        δ * Real.exp (2 * k * C * A / δ) := by
      apply add_le_add_right
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (Real.one_le_exp hZ) hδ.le
    _ = ω * (1 + (Real.exp H - 1 + ω⁻¹) * δ) *
        Real.exp (2 * k * C * A / δ) := by
      rw [hweight]
      ring
    _ ≤ ω * (1 + K * δ) * Real.exp (2 * k * C * A / δ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (add_le_add_right (mul_le_mul_of_nonneg_right hKbase hδ.le) 1) hω.le)
        (Real.exp_pos _).le
    _ ≤ ω * (1 + K * δ) * Real.exp (K * A / δ) :=
      mul_le_mul_of_nonneg_left hrate hfront

end Real

/-!
# A fixed threshold and uniform small error budgets

The positive threshold is chosen before both error budgets. One choice works
for every natural rank bounded by the fixed ambient dimension. This is a
scalar estimate only; it does not supply a geometric mass induction.
-/

open Filter Metric
open scoped Topology

namespace Real

private theorem exists_pos_interval_of_eventually_at_zero {P : ℝ → Prop}
    (hP : ∀ᶠ t in 𝓝 (0 : ℝ), P t) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 ≤ t → t ≤ η → P t := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hP
  refine ⟨r / 2, by positivity, ?_⟩
  intro t ht htη
  apply hball
  rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht]
  linarith only [hr, htη]

/-- Fix a positive threshold before the two small error budgets. The resulting
polynomial-exponential coefficient is at most `7 / 4`, uniformly in every rank
at most `d`, leaving a strict margin below the coefficient `2`. -/
theorem exists_pos_budgets_pow_mul_exp_add_le (d : ℕ) {B C Q L P : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hL : 0 ≤ L) (hP : 0 < P) :
    ∃ b : ℝ, 0 < b ∧ ∃ Δ₀ : ℝ, 0 < Δ₀ ∧ ∃ ζ₀ : ℝ, 0 < ζ₀ ∧
      ∀ k : ℕ, k ≤ d → ∀ Δ ζ : ℝ,
        0 ≤ Δ → Δ ≤ Δ₀ → 0 ≤ ζ → ζ ≤ ζ₀ →
        (1 + B * Δ) ^ k * Real.exp (2 * k * C * (Δ + b)) +
          (P * ζ + P * L * Δ + Q * Δ ^ 2) / b ≤ 7 / 4 := by
  have hbcont : ContinuousAt (fun b : ℝ => Real.exp (2 * (d : ℝ) * C * b)) 0 := by
    fun_prop
  have hbzero : Tendsto (fun b : ℝ => Real.exp (2 * (d : ℝ) * C * b))
      (𝓝 0) (𝓝 1) := by
    simpa using hbcont.tendsto
  obtain ⟨b, hb, hbsmall⟩ := exists_pos_interval_of_eventually_at_zero
    (hbzero.eventually_lt_const (by norm_num : (1 : ℝ) < 5 / 4))
  have hbexp : Real.exp (2 * (d : ℝ) * C * b) < 5 / 4 := hbsmall b hb.le le_rfl
  have hgcont : ContinuousAt (fun Δ : ℝ =>
      (1 + B * Δ) ^ d * Real.exp (2 * d * C * (Δ + b))) 0 := by
    fun_prop
  have hgzero : Tendsto (fun Δ : ℝ =>
      (1 + B * Δ) ^ d * Real.exp (2 * d * C * (Δ + b)))
      (𝓝 0) (𝓝 (Real.exp (2 * d * C * b))) := by
    simpa using hgcont.tendsto
  obtain ⟨Δg, hΔg, hgsmall⟩ := exists_pos_interval_of_eventually_at_zero
    (hgzero.eventually_lt_const (show Real.exp (2 * d * C * b) < 3 / 2 by
      linarith only [hbexp]))
  have hecont : ContinuousAt (fun Δ : ℝ => P * L * Δ + Q * Δ ^ 2) 0 := by
    fun_prop
  have hezero : Tendsto (fun Δ : ℝ => P * L * Δ + Q * Δ ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using hecont.tendsto
  obtain ⟨Δe, hΔe, hesmall⟩ := exists_pos_interval_of_eventually_at_zero
    (hezero.eventually_lt_const (by positivity : (0 : ℝ) < b / 8))
  refine ⟨b, hb, min Δg Δe, lt_min hΔg hΔe, b / (8 * P), by positivity, ?_⟩
  intro k hk Δ ζ hΔ hΔ₀ hζ hζ₀
  have hΔg' : Δ ≤ Δg := hΔ₀.trans (min_le_left _ _)
  have hΔe' : Δ ≤ Δe := hΔ₀.trans (min_le_right _ _)
  have hbase : 1 ≤ 1 + B * Δ := by
    have hnonneg : 0 ≤ B * Δ := by positivity
    linarith only [hnonneg]
  have hpow : (1 + B * Δ) ^ k ≤ (1 + B * Δ) ^ d :=
    pow_le_pow_right₀ hbase hk
  have hkd : (k : ℝ) ≤ d := by exact_mod_cast hk
  have hexponent : 2 * k * C * (Δ + b) ≤ 2 * d * C * (Δ + b) := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkd (by norm_num)) hC)
      (add_nonneg hΔ hb.le)
  have hgeom : (1 + B * Δ) ^ k * Real.exp (2 * k * C * (Δ + b)) < 3 / 2 :=
    (mul_le_mul hpow (Real.exp_le_exp.mpr hexponent) (Real.exp_pos _).le
      (pow_nonneg (le_trans zero_le_one hbase) d)).trans_lt (hgsmall Δ hΔ hΔg')
  have hpoly : P * L * Δ + Q * Δ ^ 2 < b / 8 :=
    (add_le_add (mul_le_mul_of_nonneg_left hΔe' (mul_nonneg hP.le hL))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΔ hΔe' 2) hQ)).trans_lt
        (hesmall Δe hΔe.le le_rfl)
  have hlinear : P * ζ ≤ b / 8 := by
    calc
      P * ζ ≤ P * (b / (8 * P)) := mul_le_mul le_rfl hζ₀ hζ hP.le
      _ = b / 8 := by field_simp [hP.ne']
  have herror : (P * ζ + P * L * Δ + Q * Δ ^ 2) / b ≤ 1 / 4 := by
    apply (div_le_iff₀ hb).mpr
    linarith only [hlinear, hpoly]
  linarith only [hgeom, herror]

end Real
