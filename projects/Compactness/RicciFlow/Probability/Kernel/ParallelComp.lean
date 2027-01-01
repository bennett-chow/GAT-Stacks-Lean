/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Probability.Kernel.Composition.KernelLemmas
import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# Products of measure-kernel compositions

Composing a product measure with a parallel product of kernels is the product of the separate
compositions: `(κ ∘ₘ μ) ⊗ (η ∘ₘ ν) = (κ ∥ₖ η) ∘ₘ (μ ⊗ ν)`.
-/

open ProbabilityTheory

namespace MeasureTheory.Measure

/-- Composition with a product measure splits over the factors. -/
theorem prod_comp_prod {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace X'] [MeasurableSpace Y'] (μ : Measure X) (ν : Measure Y) [SFinite μ]
    [SFinite ν] (κ : Kernel X X') (η : Kernel Y Y') [IsSFiniteKernel κ] [IsSFiniteKernel η] :
    (κ ∘ₘ μ).prod (η ∘ₘ ν) = (κ ∥ₖ η) ∘ₘ (μ.prod ν) := by
  rw [Measure.prod_comp_left, Measure.prod_comp_right, Measure.comp_assoc,
    Kernel.parallelComp_comp_parallelComp, Kernel.comp_id, Kernel.id_comp]

end MeasureTheory.Measure
