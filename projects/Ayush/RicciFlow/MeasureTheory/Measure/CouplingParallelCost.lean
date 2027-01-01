/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.Coupling
import Mathlib.Probability.Kernel.Composition.ParallelComp
import Mathlib.Probability.Kernel.Composition.MeasureComp
import RicciFlow.MeasureTheory.Measure.CouplingParallel
/-! # Costs of actual parallel pushforward couplings -/
universe u v w q a
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace MeasureTheory.Measure
/-- Averaging an actual two-kernel cost transfer preserves the middle coupling
cost, with the exact two uniform row errors added. Infinite costs are allowed. -/
theorem lintegral_parallelComp_le_add_cost
    {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace X'] [MeasurableSpace Y']
    (q : Measure (X × Y)) [IsProbabilityMeasure q]
    (κ : Kernel X X') (η : Kernel Y Y') [IsMarkovKernel κ] [IsMarkovKernel η]
    (c : X' × Y' → ℝ≥0∞) (hc : Measurable c)
    (a : X → X' → ℝ≥0∞) (ha : ∀ x, Measurable (a x))
    (b : X × Y → ℝ≥0∞) (hb : Measurable b)
    (d : Y → Y' → ℝ≥0∞)
    {A D : ℝ≥0∞} (hA : ∀ x, (∫⁻ x', a x x' ∂κ x) ≤ A)
    (hD : ∀ y, (∫⁻ y', d y y' ∂η y) ≤ D)
    (htri : ∀ x y x' y', c (x', y') ≤ a x x' + b (x, y) + d y y') :
    (∫⁻ z, c z ∂(κ ∥ₖ η) ∘ₘ q) ≤ A + (∫⁻ z, b z ∂q) + D := by
  rw [Measure.lintegral_parallelComp q κ η c hc]
  have hp (z : X × Y) :
      (∫⁻ x, ∫⁻ y, c (x, y) ∂η z.2 ∂κ z.1) ≤ A + b z + D := by
    calc
      _ ≤ ∫⁻ x, ∫⁻ y, a z.1 x + b z + d z.2 y ∂η z.2 ∂κ z.1 :=
        lintegral_mono (fun x => lintegral_mono (fun y => htri z.1 z.2 x y))
      _ = (∫⁻ x, a z.1 x ∂κ z.1) + b z + ∫⁻ y, d z.2 y ∂η z.2 := by
        simp_rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        have hsum : Measurable (fun x : X' => a z.1 x + b z) :=
          (ha z.1).add measurable_const
        rw [lintegral_add_left hsum,
          lintegral_add_left (ha z.1)]
        simp only [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := add_le_add (add_le_add (hA z.1) le_rfl) (hD z.2)
  apply (lintegral_mono hp).trans_eq
  have hsum : Measurable (fun z : X × Y => A + b z) := measurable_const.add hb
  rw [lintegral_add_left hsum, lintegral_add_left measurable_const]
  simp only [lintegral_const, measure_univ, mul_one]
end MeasureTheory.Measure
