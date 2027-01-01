/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Separation.Hausdorff

/-! One full-measure set for continuous separable parameter families. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal BigOperators

/-- A separable continuous parameter family of almost-everywhere equalities
has a single full-measure set on which every parameter equality holds. -/
theorem MeasureTheory.ae_forall_eq_of_continuous_parameter
    {X T Y : Type*} [MeasurableSpace X] (μ : Measure X)
    [TopologicalSpace T] [TopologicalSpace.SeparableSpace T] [TopologicalSpace Y] [T2Space Y]
    {f : X → T → Y} {g : T → Y} (hf : ∀ x, Continuous (f x)) (hg : Continuous g)
    (hae : ∀ t, ∀ᵐ x ∂μ, f x t = g t) :
    ∀ᵐ x ∂μ, ∀ t, f x t = g t := by
  obtain ⟨D, hD, hdense⟩ := TopologicalSpace.exists_countable_dense T
  have hcommon : ∀ᵐ x ∂μ, ∀ t ∈ D, f x t = g t :=
    (ae_ball_iff hD).mpr fun t _ => hae t
  filter_upwards [hcommon] with x hx
  intro t
  exact (Set.EqOn.closure hx (hf x) hg) (hdense t)
