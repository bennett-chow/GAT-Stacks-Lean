/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.DivisorChartBounds
import RicciFlow.Analysis.Elliptic.SectionMonomial
import RicciFlow.Analysis.Elliptic.KltAtlas

/-! # Regularizations and two limiting volumes from one resolution -/

open Metric Set Filter
open scoped Topology

namespace MeasureTheory

variable {Z ι : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
  {V : Measure Z} {u J : Z → ℝ} {ρ : ι → Z → ℝ} {a : ι → ℝ}
  {d N : ℕ} {φ : Fin N → (Fin d → ℂ) → Z} {α : Fin N → Fin d → ℝ}
  {b : Fin N → Fin d → ℕ}

/-- A common finite presentation of the squared section norms and
the principalized maximal minors. Charts may be repeated to dominate
the smooth measure by a sum of coordinate measures. -/
structure HasDivisorResolution (V : Measure Z) (u : Z → ℝ) (ρ : ι → Z → ℝ) (a : ι → ℝ)
    (J : Z → ℝ) (φ : Fin N → (Fin d → ℂ) → Z) (α : Fin N → Fin d → ℝ)
    (b : Fin N → Fin d → ℕ) : Prop where
  weights : HasDivisorWeights u ρ a
  ambient : Measurable J
  maps : ∀ k, Measurable (φ k)
  cover : V ≤ ∑ k, (polydiskArea (Fin d)).map (φ k)
  sections : ∀ k, IsDivisorChart ρ a (φ k) (α k)
  minors : ∀ k, HasResolvedMinors (J ∘ φ k) (b k)

variable [Fintype ι]

/-- Both singular densities have the required factorizations. -/
theorem HasDivisorResolution.charts (res : HasDivisorResolution V u ρ a J φ α b) :
    HasKltCharts V (sectionVolume u ρ a 0) J φ α (fun k i => b k i) :=
  ⟨res.weights.measurable_volume 0, res.ambient, res.maps, res.cover,
    fun k => (res.sections k).discrepancy res.weights,
    fun k => (res.sections k).jacobian res.weights (res.minors k)⟩

/-- The smoothing and the singular adapted measure use the very same
sections, discrepancies and coefficient. -/
theorem HasDivisorResolution.smoothing (res : HasDivisorResolution V u ρ a J φ α b)
    {δ : ℕ → ℝ} (hs : ∀ j, δ j ∈ Icc 0 1) (ht : Tendsto δ atTop (𝓝 0)) :
    HasKltSmoothing V (fun j => sectionVolume u ρ a (δ j)) (sectionVolume u ρ a 0) := by
  choose m M A hm hA bound using fun k => (res.sections k).bounds res.weights hs ht
  exact ⟨fun _ => res.weights.measurable_volume _, res.weights.measurable_volume _,
    N, d, φ, α, m, M, A, δ, res.maps, res.cover,
    fun k => (res.sections k).discrepancy res.weights, hm, hA, hs, ht, bound⟩

end MeasureTheory
