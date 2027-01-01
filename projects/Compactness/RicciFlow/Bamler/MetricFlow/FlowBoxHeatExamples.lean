/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FlowBoxConjugatePDE

/-!
# Checks of the flow-box heat and conjugate heat clauses (lanes FB-7, FB-8)

Companion of `RicciFlow.Bamler.MetricFlow.FlowBoxHeat` and
`RicciFlow.Bamler.MetricFlow.FlowBoxConjugatePDE`, for Bamler, *Compactness theory of the space
of super Ricci flows*, Inventiones 2023, Definition 9.11(4)/(5) and the proof of Theorem 9.12.

Every regular chart `φ`, restricted to its relatively open times, is a locally represented
pre-chart through `θ = id` (`RegularChart.flowBoxLocalRep_self`). So the hypothesis of the lanes
is met by every chart, and:

## Main results

- `heat_openTimes`: **`flowBox_heat` re-derives condition (4) of `φ` on its relatively open
  times**, for an arbitrary regular chart `φ`.
- `conjugate_openTimes`: `isConjugateHeatOn_flowBoxRead` for the self-representation: the read
  of a space-time function `D` by `φ` on its relatively open times solves the conjugate heat
  equation of `φ`, under the hypothesis on the chart reads of `D`.
- `isConjugateHeatOn_zero`: the zero function solves the conjugate heat equation of every metric
  family; with `D = 0` it meets that hypothesis for every chart, so all hypotheses of
  `isConjugateHeatOn_flowBoxRead` hold together (the final `example`).
-/

open Set Filter Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

noncomputable section

namespace Bamler.MetricFlow.FlowBoxHeatExamples

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- **Condition (4) of a regular chart on its relatively open times, from the flow-box lane.**
`flowBox_heat`, applied to the self-representation `RegularChart.flowBoxLocalRep_self`, gives the
field `RegularChart.heat` of `φ` for every left-open interval `J` of relatively open times. -/
theorem heat_openTimes (φ : F.RegularChart) :
    ∀ (J : Set ℝ) (hJ : J ⊆ φ.openTimes), J.OrdConnected → (∀ t ∈ J, ∃ s ∈ J, s < t) →
      ∀ u : (F.restrict (hJ.trans (φ.openTimes_subset.trans φ.times_subset))).HeatFlow,
      (∃ C : ℝ, ∀ t y, |u.value t y| ≤ C) →
      ∀ v : ℝ → φ.Carrier → ℝ,
        (∀ (t : ℝ) (ht : t ∈ J) (y : φ.Carrier),
          v t y = u.value ⟨t, ht⟩ (φ.slice ⟨t, φ.openTimes_subset (hJ ht)⟩ y)) →
        ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
          IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily φ.metric) v :=
  flowBox_heat fun r _ y => φ.flowBoxLocalRep_self y r

open scoped Classical in
/-- **`isConjugateHeatOn_flowBoxRead` for the self-representation of a chart.** If the chart
reads of a space-time function `D` solve the conjugate heat equation on the windows of a
right-open interval `J` of relatively open times of `φ`, then so does the read of `D` by `φ`
itself, on every `[c, d] ⊆ J`. -/
theorem conjugate_openTimes (φ : F.RegularChart) {J : Set ℝ} (hJ : J ⊆ φ.openTimes)
    (hJc : J.OrdConnected) (hJr : ∀ s ∈ J, ∃ t ∈ J, s < t) (D : F.SpaceTime → ℝ)
    (hD : ∀ (ψ : F.RegularChart) (c' d' : ℝ), c' ∈ J → c' ∈ ψ.openTimes → d' ∈ J →
      d' ∈ ψ.openTimes → (∃ r ∈ J, r ∈ ψ.openTimes ∧ d' < r) → c' ≤ d' →
      IsConjugateHeatOn ψ.metric c' d'
        (fun r p => if hr : r ∈ ψ.times then D (ψ.toSpaceTime (p, ⟨r, hr⟩)) else 0))
    {c d : ℝ} (hc : c ∈ J) (hd : d ∈ J) :
    IsConjugateHeatOn φ.metric c d (fun r y =>
      if hr : r ∈ φ.openTimes then D (φ.toSpaceTime (y, ⟨r, φ.openTimes_subset hr⟩)) else 0) :=
  isConjugateHeatOn_flowBoxRead (fun r _ y => φ.flowBoxLocalRep_self y r) hJ hJc hJr D hD hc hd

section Zero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I' : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I' ∞ M]

/-- The zero function solves the conjugate heat equation of every metric family. -/
theorem isConjugateHeatOn_zero (g : ℝ → SmoothRiemannianMetric I' M) (c d : ℝ) :
    IsConjugateHeatOn g c d fun _ _ => 0 where
  jointSmooth := contMDiffOn_const
  jointCont := continuousOn_const
  sliceSmooth _ _ := contMDiff_const
  equation t _ x := by
    have hlap : sliceLaplacian g t (fun _ => (0 : ℝ)) x = 0 := laplacian_const _ _ 0 x
    rw [hlap]
    simpa using hasDerivAt_const t (0 : ℝ)

end Zero

open scoped Classical in
/-- **All hypotheses of `isConjugateHeatOn_flowBoxRead` hold together**: for `D = 0` every chart
read is the zero solution, and every chart represents itself. -/
example (φ : F.RegularChart) {J : Set ℝ} (hJ : J ⊆ φ.openTimes) (hJc : J.OrdConnected)
    (hJr : ∀ s ∈ J, ∃ t ∈ J, s < t) {c d : ℝ} (hc : c ∈ J) (hd : d ∈ J) :
    IsConjugateHeatOn φ.metric c d fun r _ => if r ∈ φ.openTimes then (0 : ℝ) else 0 :=
  (conjugate_openTimes φ hJ hJc hJr (fun _ => 0)
    (fun ψ c' d' _ _ _ _ _ _ => (isConjugateHeatOn_zero ψ.metric c' d').congr fun _ _ =>
      funext fun _ => by simp) hc hd).congr fun _ _ => funext fun _ => by simp

end Bamler.MetricFlow.FlowBoxHeatExamples
