/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.RegularMassChart
import Mathlib.MeasureTheory.Measure.Restrict

/-! # A mass defined on the regular region

Push the regular measure forward by inclusion. The resulting measure
does not depend on assigned values on the complement and charges no
part of it. Identifying this mass with the geometric one is a separate
pluripotential statement.
-/

open Set Filter
open scoped Topology ContDiff

namespace MeasureTheory

variable {X Y : Type*} {i : X → Y}

/-- Compute the mass on the regular part and extend by zero. -/
noncomputable def pushRegularMass [MeasurableSpace X] [MeasurableSpace Y]
    (i : X → Y) (m : (X → ℝ) → Measure X) (w : Y → ℝ) : Measure Y :=
  (m (w ∘ i)).map i

/-- For a measurable inclusion with measurable image, the extension
is concentrated on the regular region. -/
theorem pushRegularMass_null [MeasurableSpace X] [MeasurableSpace Y]
    (mi : Measurable i) (mr : MeasurableSet (range i)) (m : (X → ℝ) → Measure X)
    (w : Y → ℝ) : ∀ᵐ y ∂pushRegularMass i m w, y ∈ range i :=
  ae_map_mem_range mr mi.aemeasurable

/-- Restricting the extended mass gives precisely the pushforward
computed from any representative agreeing on the regular part. -/
theorem pushRegularMass_restrict [MeasurableSpace X] [MeasurableSpace Y]
    (mi : Measurable i) (mr : MeasurableSet (range i)) (m : (X → ℝ) → Measure X)
    {u : X → ℝ} {w : Y → ℝ} (eq : w ∘ i = u) :
    (pushRegularMass i m w).restrict (range i) = (m u).map i := by
  rw [Measure.restrict_eq_self_of_ae_mem (pushRegularMass_null mi mr m w),
    pushRegularMass, eq]

/-- The chart topology identifies smoothness in centered coordinates
as sufficient for continuity of the regular potential. -/
theorem RegularMassChart.continuous_of_centers [TopologicalSpace X] {d : ℕ}
    {C : RegularMassChart X Y d}
    (charts : ∀ x, map (C.chart x) (𝓝 0) = 𝓝 x) {u : X → ℝ}
    (smooth : ∀ x, ContDiffAt ℝ ∞ (u ∘ C.chart x) 0) : Continuous u := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  change Tendsto u (𝓝 x) (𝓝 (u x))
  rw [← charts x, tendsto_map'_iff]
  simpa only [Function.comp_apply, C.centered] using (smooth x).continuousAt.tendsto

end MeasureTheory
