/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
/-! # Full-support probabilities with a prescribed finite integral
A dense atomic measure is weighted to control both its total mass and the
prescribed nonnegative finite function, then normalized.
-/
open Set TopologicalSpace
open scoped ENNReal
namespace MeasureTheory
/-- A nonempty separable space carries a finite full-support measure integrating
any prescribed finite measurable nonnegative function. -/
theorem exists_finiteMeasure_fullSupport_lintegral_lt_top
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [SeparableSpace X]
    [Nonempty X] (f : X → ℝ≥0∞) (hf : Measurable f) (hfinite : ∀ x, f x ≠ ∞) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ μ.IsOpenPosMeasure ∧
      (∫⁻ x, f x ∂μ) < ∞ := by
  obtain ⟨d, hd⟩ := exists_dense_seq X
  obtain ⟨c, hcpos, hcsum⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable
    (show (∞ : ℝ≥0∞) ≠ 0 from ENNReal.top_ne_zero) (fun n => 1 + f (d n))
    (fun n => ENNReal.add_ne_top.mpr ⟨by norm_num, hfinite (d n)⟩)
  let μ : Measure X := Measure.sum (fun n => (c n : ℝ≥0∞) • Measure.dirac (d n))
  have hmass : μ univ ≤ ∑' n, (1 + f (d n)) * (c n : ℝ≥0∞) := by
    simp only [μ, Measure.sum_apply_of_countable, Measure.smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.tsum_le_tsum fun n => by
      calc
        (c n : ℝ≥0∞) = 1 * (c n : ℝ≥0∞) := (one_mul _).symm
        _ ≤ (1 + f (d n)) * (c n : ℝ≥0∞) := by gcongr; exact le_add_right le_rfl
  have hμfin : IsFiniteMeasure μ := ⟨hmass.trans_lt hcsum⟩
  have hμpos : μ.IsOpenPosMeasure := by
    constructor
    intro U hU hUne
    obtain ⟨n, hn⟩ := hd.exists_mem_open hU hUne
    have hle := Measure.le_sum (fun n => (c n : ℝ≥0∞) • Measure.dirac (d n)) n U
    have hpos : 0 < ((c n : ℝ≥0∞) • Measure.dirac (d n)) U := by
      simpa only [Measure.smul_apply, Measure.dirac_apply_of_mem hn,
        smul_eq_mul, mul_one] using (ENNReal.coe_pos.mpr (hcpos n))
    exact (hpos.trans_le hle).ne'
  refine ⟨μ, hμfin, hμpos, ?_⟩
  calc
    (∫⁻ x, f x ∂μ) = ∑' n, (c n : ℝ≥0∞) * f (d n) := by
      simp only [μ, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac' _ hf,
        smul_eq_mul]
    _ ≤ ∑' n, (1 + f (d n)) * (c n : ℝ≥0∞) :=
      ENNReal.tsum_le_tsum fun n => by
        rw [mul_comm]
        gcongr
        exact le_add_left le_rfl
    _ < ∞ := hcsum

/-- Normalizing the weighted dense atomic measure gives a full-support probability
with a finite integral of the prescribed function. -/
theorem exists_probabilityMeasure_fullSupport_lintegral_lt_top
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [SeparableSpace X]
    [Nonempty X] (f : X → ℝ≥0∞) (hf : Measurable f) (hfinite : ∀ x, f x ≠ ∞) :
    ∃ μ : ProbabilityMeasure X, (μ : Measure X).IsOpenPosMeasure ∧
      (∫⁻ x, f x ∂(μ : Measure X)) < ∞ := by
  obtain ⟨ν, hνfin, hνpos, hνf⟩ :=
    exists_finiteMeasure_fullSupport_lintegral_lt_top f hf hfinite
  let := hνfin
  let := hνpos
  let : NeZero ν := ⟨Measure.measure_univ_ne_zero.mp
    (Measure.IsOpenPosMeasure.open_pos univ isOpen_univ univ_nonempty)⟩
  let μ : ProbabilityMeasure X := ((ν univ)⁻¹ • ν).toProbabilityMeasure
  have hcoe : (μ : Measure X) = (ν univ)⁻¹ • ν := rfl
  refine ⟨μ, ?_, ?_⟩
  · rw [hcoe]
    exact Measure.isOpenPosMeasure_smul ν (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  · rw [hcoe, lintegral_smul_measure, smul_eq_mul]
    exact (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (NeZero.ne (ν univ))) hνf.ne).lt_top
end MeasureTheory
