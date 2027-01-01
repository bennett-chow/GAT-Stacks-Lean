/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Local two-sided Hölder control in a specified manifold atlas. The chart and
its inverse are tied to the given homeomorphism, not unrelated coordinate maps. -/

open Set Manifold
open scoped Manifold NNReal

namespace Homeomorph
variable {n : ℕ} {X M : Type*} [MetricSpace X] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- Local Hölder control in both directions in the specified smooth-model
coordinates. Constants and exponents are local; no global bounded-diameter
assumption is hidden in a global Hölder inequality. -/
def HasLocalBiHolderCoordinates (e : X ≃ₜ M) : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    U ⊆ e ⁻¹' (extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (e x)).source ∧
    ∃ (C D α β : ℝ≥0), 0 < α ∧ α ≤ 1 ∧ 0 < β ∧ β ≤ 1 ∧
      HolderOnWith C α ((extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (e x)) ∘ e) U ∧
      HolderOnWith D β (e.symm ∘ (extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (e x)).symm)
        (((extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (e x)) ∘ e) '' U)

end Homeomorph
