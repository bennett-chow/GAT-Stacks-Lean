/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FlowBoxLocalRep
import RicciFlow.Bamler.MetricFlow.FlowBoxMetric
import RicciFlow.Bamler.MetricFlow.FlowBoxHeat
import RicciFlow.Bamler.MetricFlow.FlowBoxConjugate

/-!
# The flow box is locally represented by regular charts

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.2,
Definition 9.11 and the proof of Theorem 9.12 ("any inclusion map of a product domain on `R`
satisfies the properties of Definition 9.11"). Interface between lanes FB-5b (the metric
`flowBoxMetric`, IC-58) and FB-7/FB-8 (`flowBox_heat`, `flowBox_conjugate`) toward
`UnscathedChartRealizationK`.

For an open set `S` of the slice manifold at time `t` and a set of times `T ⊆ I` until which every
point of `S` survives, the pre-chart `(S, T, flowBoxMetric, flowBoxSlice)` is near every point and
time a regular chart read through a time-independent isometric local diffeomorphism, and its slice
maps are injective. These are exactly the hypotheses of `flowBox_heat` and `flowBox_conjugate`, so
conditions (4) and (5) of a regular chart hold for the flow box.

## Main results

- `SliceManifold.flowBoxLocalRep_flowBoxMetric`: `∀ r ∈ T, ∀ y, FlowBoxLocalRep …` for the flow box:
  the slice half `isFlowBoxLocalRep_flowBoxSlice` (IC-54) with the metric clause from FB-5b's
  pointwise chart form `inner_flowBoxMetric_eq_of_eventuallyEq`.
- `SliceManifold.injective_flowBoxSlice`: the slice maps of the flow box are injective.
- Two `example`s instantiate `flowBox_heat` and `flowBox_conjugate` for the flow box.
-/

open Set Filter Topology TopologicalSpace
open DifferentialGeometry RicciFlow.Geometry
open scoped Manifold ContDiff

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

namespace SliceManifold

variable {t : ℝ} {n : ℕ} (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-- **The flow box is locally a regular chart at every point and time**: for an open set `S` of
the slice manifold and times `T ⊆ I` until which every point of `S` survives, the pre-chart
`(S, T, flowBoxMetric, flowBoxSlice)` has a local representation `FlowBoxLocalRep` near every
`y ∈ S` and `r ∈ T`. -/
theorem flowBoxLocalRep_flowBoxMetric (S : Opens (SliceManifold F t n)) {T : Set ℝ}
    (hTI : T ⊆ I)
    (hsurv : ∀ y ∈ S, T ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
      (y : F.regularPart)) :
    ∀ r ∈ T, ∀ y : S, FlowBoxLocalRep hTI (flowBoxMetric hI hIn hcompat S)
      (fun r => flowBoxSlice hI hIn hcompat S r (hTI r.2) fun z hz => hsurv z hz r.2) y r := by
  intro r₀ hr₀ y₀
  obtain ⟨ψ, hn, θ, U, hU, hy₀, hJ₀, hθ, -, hΦ, hrep⟩ :=
    isFlowBoxLocalRep_flowBoxSlice hI hIn hcompat S hTI hsurv y₀ hr₀
  refine ⟨ψ, θ, U, T ∩ ψ.openTimes, hy₀, hJ₀, hrep _ fun r hr a ha v w => ?_⟩
  exact (inner_flowBoxMetric_eq_of_eventuallyEq hI hIn hcompat S (fun z hz => hsurv z hz hr.1)
    hr.2 hn (Filter.eventually_of_mem (hU.mem_nhds ha) fun b hb => hΦ r hr.1 hr.2 b hb)
    ((hθ ⟨a, ha⟩).mdifferentiableAt (by simp)) v w).symm

/-- **The slice maps of the flow box are injective**: the flow-box map is injective
(`injective_flowBoxMap`) and so is the slice cast (`injective_toSlice`). -/
theorem injective_flowBoxSlice (S : Opens (SliceManifold F t n)) (r : ℝ) (hrI : r ∈ I)
    (hr : ∀ y ∈ S, r ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart)) :
    Function.Injective (flowBoxSlice hI hIn hcompat S r hrI hr) :=
  (injective_toSlice hrI).comp (injective_flowBoxMap hI hIn hcompat S r hr)

/-- Condition (4) for the flow box: `flowBox_heat` applies. -/
example (S : Opens (SliceManifold F t n)) {T : Set ℝ} (hTI : T ⊆ I)
    (hsurv : ∀ y ∈ S, T ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
      (y : F.regularPart)) :=
  flowBox_heat (flowBoxLocalRep_flowBoxMetric hI hIn hcompat S hTI hsurv)

/-- Condition (5) for the flow box: `flowBox_conjugate` applies (the carrier `S` is σ-compact by
`sigmaCompactSpace_opens`, a local instance here, so the check is stated as `True`). -/
example (S : Opens (SliceManifold F t n)) {T : Set ℝ} (hTI : T ⊆ I)
    (hsurv : ∀ y ∈ S, T ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
      (y : F.regularPart)) : True := by
  have := sigmaCompactSpace_opens hI hIn S
  have := flowBox_conjugate (M' := S) (flowBoxLocalRep_flowBoxMetric hI hIn hcompat S hTI hsurv)
    fun r => injective_flowBoxSlice hI hIn hcompat S r (hTI r.2) fun z hz => hsurv z hz r.2
  trivial

end SliceManifold

end Bamler.MetricFlow

end
