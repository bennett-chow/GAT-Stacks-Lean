/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.SpecificLimits.Basic

/-! Canonical Lp control of actual pointwise limits through their increments. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace MeasureTheory

/-- A pointwise limit is controlled in canonical Lp by the initial function
and the sum of the actual successive Lp increments. -/
theorem eLpNorm_limit_le_initial_add_tsum_increments
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a : ℕ → X → ℝ) (ha : ∀ j, AEStronglyMeasurable (a j) μ)
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => a j x) atTop (𝓝 (f x))) :
    eLpNorm f p μ ≤ eLpNorm (a 0) p μ +
      ∑' j, eLpNorm (fun x => a (j + 1) x - a j x) p μ := by
  have hfinite (k : ℕ) : eLpNorm (a k) p μ ≤ eLpNorm (a 0) p μ +
      ∑ j ∈ Finset.range k, eLpNorm (fun x => a (j + 1) x - a j x) p μ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he : a (k + 1) = a k + (fun x => a (k + 1) x - a k x) := by
        funext x
        change a (k + 1) x = a k x + (a (k + 1) x - a k x)
        rw [← add_sub_assoc, add_sub_cancel_left]
      rw [he]
      apply (eLpNorm_add_le hp).trans
      apply (add_le_add ih le_rfl).trans_eq
      rw [Finset.sum_range_succ, add_assoc]
  apply Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall (fun k =>
    (hfinite k).trans (add_le_add le_rfl (ENNReal.sum_le_tsum (Finset.range k))))) ha hf hlim

/-- Geometric control of actual increments gives a finite Lp norm of the
same pointwise limit, with the full geometric-series constant. -/
theorem memLp_limit_of_geometric_increments
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a : ℕ → X → ℝ) (ha : ∀ j, AEStronglyMeasurable (a j) μ)
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => a j x) atTop (𝓝 (f x)))
    {C₀ C ρ : ℝ≥0∞} (hC₀ : C₀ ≠ ⊤) (hC : C ≠ ⊤) (hρ : ρ < 1)
    (hinit : eLpNorm (a 0) p μ ≤ C₀)
    (hinc : ∀ j, eLpNorm (fun x => a (j + 1) x - a j x) p μ ≤ C * ρ ^ j) :
    MemLp f p μ ∧ eLpNorm f p μ ≤ C₀ + C * (1 - ρ)⁻¹ := by
  have hh := (eLpNorm_limit_le_initial_add_tsum_increments μ hp a ha hf hlim).trans
    (add_le_add hinit (ENNReal.tsum_le_tsum hinc))
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric] at hh
  refine ⟨hh.trans_lt ?_, hh⟩
  apply ENNReal.add_lt_top.mpr
  refine ⟨hC₀.lt_top, ENNReal.mul_lt_top hC.lt_top ?_⟩
  exact (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hρ).ne').lt_top
end MeasureTheory
