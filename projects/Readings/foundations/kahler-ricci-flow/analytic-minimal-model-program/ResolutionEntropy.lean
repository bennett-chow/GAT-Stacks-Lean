/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.NormalizedSmoothing
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Nash–Yau entropy for the prescribed reference densities

The coefficient of the unnormalized equation is D divided by the
integral of the smoothed density. The entropy sees only the density
divided by its integral.
-/

open Filter Set Real
open scoped Topology

namespace MeasureTheory

variable {Z : Type*} [MeasurableSpace Z] {V : Measure Z} [IsFiniteMeasure V]
  {f : ℕ → Z → ℝ} {g : Z → ℝ}

/-- Uniform entropy moments after division by the prescribed mass.
We require a positive finite integral for each approximating density.
The limiting integral is positive by the chart calculation. -/
theorem HasKltSmoothing.entropy (snc : HasKltSmoothing V f g) (nz : V ≠ 0)
    (pos : ∀ j x, 0 < f j x) (mass : ∀ j, 0 < ∫ x, f j x ∂V) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ j,
      let r := fun x => f j x / ∫ y, f j y ∂V
      Integrable (fun x => r x * |log (r x)| ^ k) V ∧
        (∫ x, r x * |log (r x)| ^ k ∂V) ≤ K := by
  have hf := fun j => Eventually.of_forall (f := ae V) (pos j)
  obtain ⟨p, hp, G, iG, dom⟩ := snc.envelope
  let c := fun j => 1 / ∫ x, f j x ∂V
  have lim : Tendsto c atTop (𝓝 (1 / ∫ x, g x ∂V)) :=
    (resolution_normalizer hp iG snc.1 hf dom (snc.convergence.mono fun _ h => h.2)
      (snc.total nz hf) tendsto_const_nhds zero_lt_one).1
  obtain ⟨M, hM⟩ := lim.bddAbove_range
  let r := fun j x => f j x / ∫ y, f j y ∂V
  have hr : ∀ j, ∀ᵐ x ∂V, 0 < r j x :=
    fun j => Eventually.of_forall fun x => div_pos (pos j x) (mass j)
  have major : ∀ j, ∀ᵐ x ∂V, |r j x ^ p| ≤ M ^ p * G x := by
    intro j
    filter_upwards [dom j] with x hx
    have hj : c j ≤ M := hM (mem_range_self j)
    have hc : 0 < c j := one_div_pos.mpr (mass j)
    rw [show r j x = c j * f j x by simp [r, c, div_eq_inv_mul],
      mul_rpow hc.le (pos j x).le, abs_mul, abs_of_nonneg (rpow_nonneg hc.le p)]
    exact mul_le_mul (rpow_le_rpow hc.le hj (zero_lt_one.trans hp).le) hx
      (abs_nonneg _) (rpow_nonneg (hc.le.trans hj) _)
  obtain ⟨B, ib, hb⟩ := entropy_envelope hp (iG.const_mul (M ^ p)) hr major k
  refine ⟨max 1 (∫ x, B x ∂V), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun j => ?_⟩
  have mr : Measurable (r j) := (snc.1 j).div_const _
  have mi : AEStronglyMeasurable (fun x => r j x * |log (r j x)| ^ k) V :=
    (mr.mul (mr.log.norm.pow_const k)).aestronglyMeasurable
  have it := ib.mono' mi (hb j)
  exact ⟨it, (integral_mono_ae it ib
    ((hb j).mono fun _ h => (le_abs_self _).trans h)).trans (le_max_right _ _)⟩

end MeasureTheory
