/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Relative strip bounds in measured product boxes

These estimates use a Lebesgue line factor and an arbitrary s-finite transverse
measure. They give uniform bounds on longitudinal strips and averages without an
absolute lower bound on transverse volume. They support the relative-volume
route for CN15 Claim 6; measure splitting for Ricci limits (CC I Proposition 1.35)
and passage from the limit to approximating boxes remain separate open results.
-/

open Set MeasureTheory
open scoped ENNReal
namespace MeasureTheory

variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]

/-- A longitudinal strip has at most its relative width times the box measure.
This unnormalized inequality also permits zero or infinite transverse measure. -/
theorem thin_box_strip_relative_bound (S : Set Y) (a t L δ : ℝ)
    (hL : 0 < L) (hδ : 0 ≤ δ) :
    (volume.prod ν) {z : ℝ × Y | z ∈ Ioo (a - L) (a + L) ×ˢ S ∧ |z.1 - t| ≤ δ} ≤
      ENNReal.ofReal (δ / L) * (volume.prod ν) (Ioo (a - L) (a + L) ×ˢ S) := by
  have hsub : {z : ℝ × Y | z ∈ Ioo (a - L) (a + L) ×ˢ S ∧ |z.1 - t| ≤ δ} ⊆
      Icc (t - δ) (t + δ) ×ˢ S := by
    intro z hz
    refine ⟨?_, hz.1.2⟩
    rcases abs_le.mp hz.2 with ⟨hlo, hhi⟩
    constructor <;> linarith
  calc
    _ ≤ (volume.prod ν) (Icc (t - δ) (t + δ) ×ˢ S) := measure_mono hsub
    _ = ENNReal.ofReal (2 * δ) * ν S := by
      rw [Measure.prod_prod, Real.volume_Icc]
      congr 2
      ring
    _ = _ := by
      rw [Measure.prod_prod, Real.volume_Ioo, ← mul_assoc,
        ← ENNReal.ofReal_mul (div_nonneg hδ hL.le)]
      congr 2
      field_simp
      ring

/-- The relative strip estimate for a box of positive finite measure. -/
theorem thin_box_strip_normalized_bound (S : Set Y) (hS0 : ν S ≠ 0) (hSfin : ν S ≠ ⊤)
    (a t L δ : ℝ) (hL : 0 < L) (hδ : 0 ≤ δ) :
    (volume.prod ν) {z : ℝ × Y | z ∈ Ioo (a - L) (a + L) ×ˢ S ∧ |z.1 - t| ≤ δ} /
        (volume.prod ν) (Ioo (a - L) (a + L) ×ˢ S) ≤ ENNReal.ofReal (δ / L) := by
  have hbox : (volume.prod ν) (Ioo (a - L) (a + L) ×ˢ S) =
      ENNReal.ofReal (2 * L) * ν S := by
    rw [Measure.prod_prod, Real.volume_Ioo]
    congr 2
    ring
  have hzero : (volume.prod ν) (Ioo (a - L) (a + L) ×ˢ S) ≠ 0 := by
    rw [hbox]
    exact mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) hS0
  have htop : (volume.prod ν) (Ioo (a - L) (a + L) ×ˢ S) ≠ ⊤ := by
    rw [hbox]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSfin
  apply (ENNReal.div_le_iff hzero htop).mpr
  exact thin_box_strip_relative_bound ν S a t L δ hL hδ


/-- A bounded nonnegative function with a better bound away from a thin strip
has a controlled normalized average. No measurability of the function is needed. -/
theorem thin_box_average_le (S : Set Y) (hS : MeasurableSet S)
    (hS0 : ν S ≠ 0) (hSfin : ν S ≠ ⊤) (a t L δ : ℝ) (hL : 0 < L) (hδ : 0 ≤ δ)
    (f : ℝ × Y → ℝ≥0∞) (C ε : ℝ≥0∞)
    (hbound : ∀ z ∈ Ioo (a - L) (a + L) ×ˢ S, f z ≤ C)
    (hgood : ∀ z ∈ Ioo (a - L) (a + L) ×ˢ S, δ < |z.1 - t| → f z ≤ ε) :
    (∫⁻ z in Ioo (a - L) (a + L) ×ˢ S, f z ∂volume.prod ν) /
      (volume.prod ν) (Ioo (a - L) (a + L) ×ˢ S) ≤ C * ENNReal.ofReal (δ / L) + ε := by
  classical
  let U := Ioo (a - L) (a + L) ×ˢ S
  let B := {z : ℝ × Y | z ∈ U ∧ |z.1 - t| ≤ δ}
  have hU : MeasurableSet U := measurableSet_Ioo.prod hS
  have hB : MeasurableSet B := by
    dsimp only [B]
    simp_rw [abs_le]
    exact hU.inter ((measurableSet_le measurable_const
      (measurable_fst.sub measurable_const)).inter
      (measurableSet_le (measurable_fst.sub measurable_const) measurable_const))
  have hBU : B ⊆ U := fun _ hz => hz.1
  have hbox : (volume.prod ν) U = ENNReal.ofReal (2 * L) * ν S := by
    dsimp only [U]
    rw [Measure.prod_prod, Real.volume_Ioo]
    congr 2
    ring
  have hzero : (volume.prod ν) U ≠ 0 := by
    rw [hbox]
    exact mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) hS0
  have htop : (volume.prod ν) U ≠ ⊤ := by
    rw [hbox]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSfin
  apply (ENNReal.div_le_iff hzero htop).mpr
  have hpoint : ∀ z ∈ U, f z ≤ B.indicator (fun _ => C) z + ε := by
    intro z hz
    by_cases hb : z ∈ B
    · rw [indicator_of_mem hb]
      exact (hbound z hz).trans le_self_add
    · rw [indicator_of_notMem hb, zero_add]
      apply hgood z hz
      exact lt_of_not_ge (fun hh => hb ⟨hz, hh⟩)
  calc
    _ ≤ ∫⁻ z in U, B.indicator (fun _ => C) z + ε ∂volume.prod ν :=
      setLIntegral_mono' hU hpoint
    _ = C * (volume.prod ν) B + ε * (volume.prod ν) U := by
      rw [lintegral_add_left (measurable_const.indicator hB), setLIntegral_indicator hB,
        inter_eq_left.mpr hBU, lintegral_const, lintegral_const,
        Measure.restrict_apply_univ, Measure.restrict_apply_univ]
    _ ≤ C * (ENNReal.ofReal (δ / L) * (volume.prod ν) U) + ε * (volume.prod ν) U :=
      add_le_add (mul_le_mul' le_rfl
        (thin_box_strip_relative_bound ν S a t L δ hL hδ)) le_rfl
    _ = _ := by rw [← mul_assoc, ← add_mul]

end MeasureTheory
