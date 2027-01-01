/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Probability.Kernel.Composition.CompMap
/-! # Reflecting kernel composition through measurable target embeddings -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
universe u v w
namespace ProbabilityTheory.Kernel
/-- A measurable target embedding reflects a kernel composition equation.
Neither Markov normalization, metric structure nor surjectivity is required. -/
theorem comp_eq_of_target_maps
    {X Y Z T : Type*} [MeasurableSpace X] [MeasurableSpace T]
    [MeasurableSpace Y] [MeasurableSpace Z]
    (j : Y → Z) (hj : MeasurableEmbedding j)
    (κ : Kernel X Y) (ρ : Kernel X Z) (β : Kernel T X) (η : Kernel T Y)
    (hκ : κ.map j = ρ) (hcomp : ρ ∘ₖ β = η.map j) :
    κ ∘ₖ β = η := by
  have hh : (κ ∘ₖ β).map j = η.map j := by rw [Kernel.map_comp, hκ, hcomp]
  apply Kernel.ext
  intro x
  apply hj.map_injective
  rw [← Kernel.map_apply _ hj.measurable x, ← Kernel.map_apply _ hj.measurable x]
  exact congrArg (fun k : Kernel T Z => k x) hh
end ProbabilityTheory.Kernel
