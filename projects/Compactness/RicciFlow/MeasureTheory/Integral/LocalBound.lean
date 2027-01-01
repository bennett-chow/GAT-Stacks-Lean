/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
/-! # Recovering a pointwise bound from a positive-mass region -/
open Filter

namespace MeasureTheory
/-- A local pointwise comparison and nonnegative total integral bound control a real number.
The positive-mass region need not contain a point attaining an integral average. -/
theorem le_integral_div_measure_add_of_local_le {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsFiniteMeasure μ] {f : A → ℝ} (hfi : Integrable f μ)
    (hf : ∀ x, 0 ≤ f x) {S : Set A} (hS : MeasurableSet S)
    (hpos : 0 < μ.real S) {c e : ℝ} (h : ∀ x ∈ S, c ≤ f x + e) :
    c ≤ (∫ x, f x ∂μ) / μ.real S + e := by
  have hb := setIntegral_mono_on (f := fun _ => c - e) (g := f)
    (integrable_const _) hfi.integrableOn hS (fun x hx => by linarith [h x hx])
  have hi := setIntegral_le_integral (s := S) hfi (Eventually.of_forall hf)
  rw [integral_const] at hb
  simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul] at hb
  have hc : (c - e) * μ.real S ≤ ∫ x, f x ∂μ := by
    change μ.real S * (c - e) ≤ _ at hb
    nlinarith
  exact (sub_le_iff_le_add).mp ((le_div_iff₀ hpos).mpr hc)
end MeasureTheory
