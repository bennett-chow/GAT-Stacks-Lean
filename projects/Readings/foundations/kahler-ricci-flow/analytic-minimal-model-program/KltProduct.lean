/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.KltDescent
import Mathlib.MeasureTheory.Integral.Prod

/-! # The flat factor preserves the spatial power -/

open Set

namespace MeasureTheory

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {σ : Measure X} {θ : Measure Y} {ι : X → Y}

/-- Retain a specified exponent and compute the cost in the
unnormalized volume. In probability volume the cost is one. -/
theorem product_density_moment [SFinite θ] (ν : Measure Z) [IsFiniteMeasure ν]
    {r : Y → ℝ} {p : ℝ} (int : Integrable (fun y => r y ^ p) θ) :
    Integrable (fun y : Y × Z => r y.1 ^ p) (θ.prod ν) ∧
      (∫ y, r y.1 ^ p ∂θ.prod ν) = ν.real univ * ∫ y, r y ^ p ∂θ := by
  exact ⟨int.comp_fst ν, integral_fun_fst (fun y => r y ^ p)⟩

/-- The regular inclusion on the product need only act on the first
factor. Both the volume and the moment are taken after pushforward. -/
theorem HasKltVolume.product [SFinite σ] (data : HasKltVolume ι σ θ)
    (ν : Measure Z) [IsFiniteMeasure ν] {j : X × Z → Y × Z}
    (incl : ∀ x, j x = (ι x.1, x.2)) :
    HasHigherDensity ((σ.prod ν).map j) (θ.prod ν) := by
  obtain ⟨r, p, mr, pos, hp, int, eq⟩ := data.higher
  refine ⟨fun y => r y.1, p, mr.comp measurable_fst, fun _ => pos _, hp,
    int.comp_fst ν, ?_⟩
  have same : j = Prod.map ι id := funext incl
  rw [same, ← Measure.map_prod_map σ ν data.1.measurable measurable_id,
    Measure.map_id, eq, prod_withDensity_left mr.ennreal_ofReal]

end MeasureTheory
