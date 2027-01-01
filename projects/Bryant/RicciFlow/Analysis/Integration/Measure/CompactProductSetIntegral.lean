/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Continuous integrals on compact parameter products -/
noncomputable section
open Set Filter MeasureTheory
namespace RicciFlow.Analysis.Integration.Measure

/-- Joint continuity on a compact parameter product gives continuous integrals
on any measurable subset of its compact integration factor. No boundary-null
assumption or regularity outside the original product is needed. -/
theorem continuousOn_setIntegral_of_compact_product
    {P X : Type*} [TopologicalSpace P] [FirstCountableTopology P] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {S : Set P} {K V : Set X} (hS : IsCompact S) (hK : IsCompact K)
    (hV : MeasurableSet V) (hVK : V ⊆ K) {F : P → X → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (S ×ˢ K)) :
    ContinuousOn (fun p => ∫ x in V, F p x ∂μ) S := by
  let : IsFiniteMeasure (μ.restrict V) :=
    isFiniteMeasure_restrict.mpr (ne_of_lt ((measure_mono hVK).trans_lt hK.measure_lt_top))
  obtain ⟨B, hB⟩ := (hS.prod hK).exists_bound_of_continuousOn hF
  apply continuousOn_of_dominated (bound := fun _ => B)
  · intro p hp
    exact (hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨hp, hVK hx⟩)).aestronglyMeasurable hV
  · intro p hp
    filter_upwards [ae_restrict_mem hV] with x hx
    exact hB (p, x) ⟨hp, hVK hx⟩
  · exact integrable_const B
  · filter_upwards [ae_restrict_mem hV] with x hx
    exact hF.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun p hp => ⟨hp, hVK hx⟩)

end RicciFlow.Analysis.Integration.Measure
