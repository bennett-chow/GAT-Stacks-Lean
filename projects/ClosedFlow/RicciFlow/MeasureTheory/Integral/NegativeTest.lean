/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # A nonpositive density is bounded above by a supported test pairing -/
set_option autoImplicit false
noncomputable section
open Set Filter
namespace MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A [0,1]-valued measurable test supported in a measurable region gives an
upper bound for the integral of a nonpositive density on that region. Local
integrability suffices, and integrability of the whole-space pairing is derived. -/
theorem setIntegral_nonpos_le_integral_test {B : Set X} (hB : MeasurableSet B)
    {v q : X → ℝ} (hv : IntegrableOn v B μ) (hv0 : ∀ x ∈ B, v x ≤ 0)
    (hq : Measurable q) (hq01 : ∀ x, q x ∈ Icc (0 : ℝ) 1)
    (hqs : Function.support q ⊆ B) :
    Integrable (fun x => q x * v x) μ ∧
      (∫ x in B, v x ∂μ) ≤ ∫ x, q x * v x ∂μ := by
  have hbound : ∀ x, ‖q x‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (hq01 x).1]
    exact (hq01 x).2
  have hi : IntegrableOn (fun x => q x * v x) B μ :=
    hv.bdd_mul hq.aestronglyMeasurable
      (Eventually.of_forall hbound)
  have hz : ∀ x, x ∉ B → q x * v x = 0 := by
    intro x hx
    have hqx : q x = 0 := by
      by_contra hn
      exact hx (hqs hn)
    rw [hqx, zero_mul]
  have heq : B.indicator (fun x => q x * v x) = fun x => q x * v x := by
    funext x
    by_cases hx : x ∈ B
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, hz x hx]
  refine ⟨heq ▸ (integrable_indicator_iff hB).mpr hi, ?_⟩
  calc
    (∫ x in B, v x ∂μ) ≤ ∫ x in B, q x * v x ∂μ := by
      apply setIntegral_mono_on hv hi hB
      intro x hx
      simpa only [one_mul] using mul_le_mul_of_nonpos_right (hq01 x).2 (hv0 x hx)
    _ = ∫ x, q x * v x ∂μ := setIntegral_eq_integral_of_forall_compl_eq_zero hz

end MeasureTheory
