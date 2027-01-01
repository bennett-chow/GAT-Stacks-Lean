/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integral lower bounds from the mass of a measurable set
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped Topology
namespace MeasureTheory
open Set
lemma mul_measure_le_integral_of_lower_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hi : Integrable f μ)
    (hn : ∀ x, 0 ≤ f x) {s : Set X} (hs : MeasurableSet s) {c : ℝ}
    (hc : ∀ x ∈ s, c ≤ f x) : c * (μ s).toReal ≤ ∫ x, f x ∂μ := by
  have hb := setIntegral_mono_on (integrable_const c) hi.integrableOn hs hc
  have hb' := setIntegral_le_integral hi (ae_of_all _ hn) (s := s)
  simpa only [setIntegral_const, smul_eq_mul, mul_comm, Measure.real] using hb.trans hb'
end MeasureTheory
