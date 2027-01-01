/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FlowBoxConjugate
import RicciFlow.Bamler.MetricFlow.FlowBoxHeat

/-!
# Checks of Definition 9.11(4)–(5) for flow-box pre-charts

Companion of `FlowBoxConjugate` and `FlowBoxHeat` (lanes FB-7 and FB-8). Bamler, *Compactness
theory of the space of super Ricci flows*, Inventiones 2023, Definition 9.11(4), (5).

- `conjugate_openTimes`: **non-vacuity**. For every regular chart `φ`, `flowBox_conjugate` applied
  to the self-representation `RegularChart.flowBoxLocalRep_self` (`θ = id`) gives condition (5)
  for `φ` restricted to its relatively open times, for every conjugate heat flow over every
  right-open subinterval.
- **Field types.** A regular chart whose pre-chart data is locally represented at all its times
  can be rebuilt with `heat := flowBox_heat …` and `conjugate := flowBox_conjugate …`: the two
  theorems have exactly the types of the structure fields `RegularChart.heat` and
  `RegularChart.conjugate`, as FB-9's assembly needs.
-/

open Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bamler.MetricFlow.FlowBoxConjugateExamples

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

attribute [local instance] borelOf

/-- **Condition (5) recovered on the relatively open times of any regular chart** (non-vacuity of
`flowBox_conjugate`): with the self-representation `θ = id`, every conjugate heat flow over a
right-open subinterval `J ⊆ openTimes φ` has a density `v ≥ 0` with `φ_t^* μ_t = v_t dg'_t` at
every `t ∈ J`, solving `□* v = 0` on every `[c, d] ⊆ J`. -/
theorem conjugate_openTimes (φ : F.RegularChart) :
    ∀ (J : Set ℝ) (hJ : J ⊆ φ.openTimes), J.OrdConnected → (∀ s ∈ J, ∃ t ∈ J, s < t) →
      ∀ μ : (F.restrict (hJ.trans (φ.openTimes_subset.trans φ.times_subset))).ConjugateHeatFlow,
      ∃ v : ℝ → φ.Carrier → ℝ, (∀ t ∈ J, ∀ y, 0 ≤ v t y) ∧
        (∀ (t : ℝ) (ht : t ∈ J),
          Measure.comap (φ.slice ⟨t, φ.openTimes_subset (hJ ht)⟩)
              (μ.probability ⟨t, ht⟩).toMeasure =
            (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)).withDensity
              fun y => ENNReal.ofReal (v t y)) ∧
        ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsConjugateHeatOn φ.metric c d v :=
  flowBox_conjugate (fun r _ y => φ.flowBoxLocalRep_self y r)
    fun r => φ.injective_slice ⟨r, φ.openTimes_subset r.2⟩

/-- **The two flow-box theorems have exactly the field types of a regular chart**: a regular chart
whose own data is locally represented at all its times is rebuilt with its heat and conjugate
fields replaced by `flowBox_heat` and `flowBox_conjugate`. -/
example (φ : F.RegularChart)
    (hrep : ∀ r ∈ φ.times, ∀ y, FlowBoxLocalRep φ.times_subset φ.metric φ.slice y r) :
    F.RegularChart :=
  { φ with
    heat := flowBox_heat hrep
    conjugate := flowBox_conjugate hrep φ.injective_slice }

end Bamler.MetricFlow.FlowBoxConjugateExamples

end
