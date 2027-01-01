/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ExcursionVolume
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # A submean cannot support a peak on a small set

The probability measure may depend on the center and on the grid.
A bound on its mass on the single excursion set is sufficient.
-/

open Set Filter

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {σ : Measure X} [IsProbabilityMeasure σ]
  {u v : X → ℝ} {x : X} {d B : ℝ}

/-- Estimate the average by integrating d above the initial value
off the excursion set and adding the full possible rise on that set. -/
theorem upper_of_submean_tail (hd : 0 < d)
    (mu : Measurable u) (mv : Measurable v) (bound : ∀ z, u z - v z ≤ B)
    (osc : ∀ᵐ z ∂σ, v z ≤ v x + d) (iu : Integrable u σ)
    (mean : u x ≤ (∫ z, u z ∂σ) + d) :
    u x ≤ v x + 3 * d + σ.real {z | d ≤ max (u z - v z) 0} * B := by
  let A := {z | d ≤ max (u z - v z) 0}
  have ma : MeasurableSet A :=
    measurableSet_le measurable_const ((mu.sub mv).max measurable_const)
  have cmp : ∀ᵐ z ∂σ, u z ≤ v x + 2 * d + A.indicator (fun _ => B) z := by
    filter_upwards [osc] with z hz
    by_cases hit : z ∈ A
    · rw [indicator_of_mem hit]
      linarith [bound z]
    rw [indicator_of_notMem hit]
    change ¬ d ≤ max (u z - v z) 0 at hit
    have small := (le_max_left (u z - v z) 0).trans_lt (lt_of_not_ge hit)
    linarith
  have base : Integrable (fun _ : X => v x + 2 * d) σ := integrable_const _
  have part : Integrable (A.indicator (fun _ => B)) σ := (integrable_const _).indicator ma
  have up := integral_mono_ae iu (base.add part) cmp
  simp only [Pi.add_apply] at up
  rw [integral_add base part, integral_const, probReal_univ, one_smul,
    integral_indicator_const _ ma, smul_eq_mul] at up
  change u x ≤ v x + 3 * d + σ.real A * B
  linarith

end MeasureTheory
