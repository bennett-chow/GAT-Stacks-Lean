/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPartSecondCountable
import RicciFlow.Bamler.MetricFlow.NaturalTopologyExamples
import RicciFlow.Bamler.MetricFlow.RegularPartSmoothFlow
import RicciFlow.Bamler.MetricFlow.ShrinkingSolitonRoundSphere

/-!
# Second countability of the regular part: a witness and a counterexample

Companion to `RegularPartSecondCountable` (Bamler, *Compactness theory of the space of super
Ricci flows*, Inventiones 2023, Theorem 9.12(a), second countability of `R`).

## Non-vacuity: the shrinking round sphere

`roundSphereMetricFlow` is the metric flow over `(-∞, 0)` of the shrinking round 2-sphere
`g_t = |t| g₀` (`ShrinkingSolitonRoundSphere`), built with the heat kernel of the compact
evolving heat-kernel theorem, as in IC-6
(`regularPart_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ_of_isRicciFlowOn`). Its regular
part is everything and nonempty, and the paper-setting theorem
`secondCountableTopology_regularPart_of_ordConnected_of_noMinOrder` applies: `R` is second
countable, hence so is the whole space-time.

## The isolated-time counterexample

The repository's Definition 9.11 makes sense over any set of times. `isolatedTimeFlow` is the
metric flow over the single time `I = {0}` with slice `X_0 = ℝ`; the kernel and Gaussian laws are
vacuous or trivial over one time. Every point is regular through a `0`-dimensional chart
(`isolatedTimeChart`): the chart manifold is `ℝ⁰`, the chart interval is `{0}`, the Ricci flow is
the constant Euclidean metric, and conditions (4) and (5) are vacuous because `{0}` has no
left-open or right-open nonempty subinterval. Every point is isolated, since `0` is not a
left-accumulation time of `{0}`. So `R = 𝒳` is an uncountable discrete space and is not second
countable (`not_secondCountableTopology_regularPart_isolatedTimeFlow`). So the countability
condition of `secondCountableTopology_regularPart_iff` can fail, and some hypothesis on `I` is
needed. The paper's `I` is left-open, so this does not affect the paper.

## The single-time family

`secondCountableTopology_regularPart_singleTime_iff` tests the criterion on a whole family: for
the single-time flow `singleTime t X` (`NaturalTopologyExamples`) with an arbitrary complete
separable slice `X`, every point is regular through a `0`-dimensional chart (`singleTimeChart`),
and `R` is second countable iff `X` is countable. The isolated-time flow is the case `t = 0`,
`X = ℝ` (`isolatedTimeFlow_eq_singleTime`). This promotes the consumer C5 of the IC-15 review.
The family is stated for `X : Type`, that is in universe `0`, although `singleTime` accepts
`X : Type u`: a regular chart's carrier lives in the universe of the slices
(`RegularChart.Carrier : Type u`), and the carrier of `singleTimeChart` is `ℝ⁰ : Type`.
-/

open Set Filter MeasureTheory Topology TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bamler.SmoothFlow.ShrinkingRoundSphere

/-- **The metric flow of the shrinking round 2-sphere** over `(-∞, 0)`, built from the heat kernel
of the compact evolving heat-kernel theorem (journal Theorem 3.36). -/
abbrev roundSphereMetricFlow : MetricFlow (Iio (0 : ℝ)) :=
  evolvingMetricFlowOfSuperRicciFlowOn ordConnected_Iio
    (metricFamilySmoothOn_of_forall_locallySmooth isRicciFlowOn_flow.locallySmooth)
    (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth flow ordConnected_Iio
      isRicciFlowOn_flow.locallySmooth)
    (isRicciFlowOn_flow.isSuperRicciFlowOn.mono interior_subset)

/-- Every point of the metric flow of the shrinking round sphere is regular (IC-6). -/
theorem regularPart_roundSphereMetricFlow_eq_univ : roundSphereMetricFlow.regularPart = univ :=
  regularPart_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ_of_isRicciFlowOn ordConnected_Iio
    (fun t ht => ⟨t - 1, show t - 1 < 0 by linarith [show t < 0 from ht], by linarith⟩)
    isRicciFlowOn_flow

/-- The regular part of the metric flow of the shrinking round sphere is nonempty. -/
theorem nonempty_regularPart_roundSphereMetricFlow :
    roundSphereMetricFlow.regularPart.Nonempty := by
  rw [regularPart_roundSphereMetricFlow_eq_univ]
  have hpt : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    simp
  exact ⟨⟨⟨-1, show (-1 : ℝ) < 0 by norm_num⟩, ⟨_, hpt⟩⟩, trivial⟩

/-- **Journal Theorem 9.12(a), second countability, on the shrinking round sphere**: the
paper-setting result applies to this metric flow over the left-open interval `(-∞, 0)`. -/
theorem secondCountableTopology_regularPart_roundSphereMetricFlow :
    SecondCountableTopology roundSphereMetricFlow.regularPart :=
  secondCountableTopology_regularPart_of_ordConnected_of_noMinOrder ordConnected_Iio

/-- The whole space-time of the metric flow of the shrinking round sphere is second countable,
since its regular part is everything. -/
theorem secondCountableTopology_spaceTime_roundSphereMetricFlow :
    SecondCountableTopology roundSphereMetricFlow.SpaceTime := by
  have h := secondCountableTopology_regularPart_roundSphereMetricFlow
  rw [regularPart_roundSphereMetricFlow_eq_univ] at h
  exact (Homeomorph.Set.univ _).symm.secondCountableTopology

end Bamler.SmoothFlow.ShrinkingRoundSphere

namespace Bamler.MetricFlow

/-- The only time of a single-time set `{a}`, as an element of the subtype, is not a
left-accumulation time (the subtype form of `not_isLeftAccumulationTime_singleton`). -/
theorem not_isLeftAccumulationTime_coe_singleton {a : ℝ} (t : ({a} : Set ℝ)) :
    ¬ IsLeftAccumulationTime ({a} : Set ℝ) t := by
  rw [show (t : ℝ) = a from t.2]
  exact not_isLeftAccumulationTime_singleton a

/-- **The isolated-time flow**: the metric flow over the single time `{0}` with slice `ℝ`. The
transition kernel is the identity; the Gaussian regularization law is vacuous. -/
def isolatedTimeFlow : MetricFlow.{0} ({0} : Set ℝ) where
  Slice _ := ℝ
  metric _ := inferInstance
  complete _ := inferInstance
  separable _ := inferInstance
  measurableSpace _ := inferInstance
  borelSpace _ := inferInstance
  kernel _ _ _ := ProbabilityTheory.Kernel.id
  markov _ _ _ := inferInstance
  kernel_refl _ := rfl
  kernel_comp _ _ _ _ _ := by simp
  gaussian_regularization s t hst _ _ _ _ _ := by
    have h : (s : ℝ) < t := hst
    rw [mem_singleton_iff.mp s.2, mem_singleton_iff.mp t.2] at h
    exact absurd h (lt_irrefl _)

/-- Every point of the isolated-time flow is isolated in the natural topology. -/
theorem isOpen_singleton_isolatedTimeFlow (x : isolatedTimeFlow.SpaceTime) :
    IsOpen ({x} : Set isolatedTimeFlow.SpaceTime) :=
  isolatedTimeFlow.isOpen_singleton_of_not_leftAccumulation x
    (not_isLeftAccumulationTime_coe_singleton x.time)

/-- The natural topology of the isolated-time flow is discrete. -/
instance discreteTopology_isolatedTimeFlow : DiscreteTopology isolatedTimeFlow.SpaceTime :=
  discreteTopology_iff_isOpen_singleton.mpr isOpen_singleton_isolatedTimeFlow

/-- Within a single time `{t}`, every rate is a derivative: the condition is vacuous. -/
private theorem hasDerivWithinAt_singleton' {f : ℝ → ℝ} (f' : ℝ) {t : ℝ} :
    HasDerivWithinAt f f' {t} t := by
  rw [hasDerivWithinAt_iff_isLittleO, nhdsWithin_singleton]
  simp [Asymptotics.isLittleO_pure]

/-- **The `0`-dimensional regular chart through a point `a` of the isolated-time flow.** The chart
manifold is `ℝ⁰`, the chart interval is `{0}`, and the Ricci flow is the constant Euclidean
metric. Condition (2) holds since space-time is discrete; (3) since `ℝ⁰` is a point; (4) and (5)
are vacuous since `{0}` has no left-open or right-open nonempty subinterval. -/
def isolatedTimeChart (a : ℝ) : isolatedTimeFlow.RegularChart where
  dim := 0
  Carrier := EuclideanSpace ℝ (Fin 0)
  times := {0}
  ordConnected_times := ordConnected_singleton
  times_subset _ h := h
  metric _ := euclideanMetric
  isRicciFlowOn :=
    { locallySmooth := fun c _ d _ _ => metricFamilyLocallySmoothOn_const _ c d
      equation := fun t ht _ _ _ => by
        rw [mem_singleton_iff.mp ht]
        exact hasDerivWithinAt_singleton' _ }
  slice _ _ := a
  isOpenEmbedding := by
    refine .of_continuous_injective_isOpenMap continuous_of_discreteTopology
      (fun _ _ _ => Subsingleton.elim _ _) fun U _ => isOpen_discrete _
  localIsometry _ p := ⟨univ, univ_mem, fun a' _ b' _ => by
    rw [Subsingleton.elim a' p, Subsingleton.elim b' p, riemannianEDistOf_self]
    exact edist_self (α := ℝ) a⟩
  heat J hJ _ hJl _ _ _ _ c hc := by
    obtain ⟨s, hs, hsc⟩ := hJl c hc
    rw [mem_singleton_iff.mp (hJ hs), mem_singleton_iff.mp (hJ hc)] at hsc
    exact absurd hsc (lt_irrefl _)
  conjugate J hJ _ hJr _ := by
    have hJe : ∀ t ∈ J, False := fun t ht => by
      obtain ⟨r, hr, htr⟩ := hJr t ht
      rw [mem_singleton_iff.mp (hJ hr), mem_singleton_iff.mp (hJ ht)] at htr
      exact lt_irrefl _ htr
    exact ⟨0, fun t ht => (hJe t ht).elim, fun t ht => (hJe t ht).elim,
      fun c hc => (hJe c hc).elim⟩

/-- **Every point of the isolated-time flow is regular.** -/
theorem regularPart_isolatedTimeFlow_eq_univ : isolatedTimeFlow.regularPart = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨⟨t, ht⟩, a⟩ := x
  obtain rfl : t = 0 := ht
  exact ⟨isolatedTimeChart a, self_mem_nhdsWithin,
    ((0 : EuclideanSpace ℝ (Fin 0)), ⟨0, mem_singleton 0⟩), rfl⟩

/-- **The regular part of the isolated-time flow is not second countable**: it is an uncountable
discrete space. All its points sit at the time `0`, which is not a left-accumulation time of
`{0}`, so `secondCountableTopology_regularPart_iff` would make the slice `ℝ` countable. -/
theorem not_secondCountableTopology_regularPart_isolatedTimeFlow :
    ¬ SecondCountableTopology isolatedTimeFlow.regularPart := by
  rw [secondCountableTopology_regularPart_iff]
  intro hc
  have hinj : Function.Injective fun a : ℝ =>
      (⟨⟨0, rfl⟩, a⟩ : isolatedTimeFlow.SpaceTime) := fun a b h =>
    congrArg (fun x : isolatedTimeFlow.SpaceTime => (show ℝ from x.point)) h
  refine Cardinal.not_countable_real ((hc.preimage hinj).mono fun a _ => ?_)
  refine ⟨?_, not_isLeftAccumulationTime_coe_singleton _⟩
  rw [regularPart_isolatedTimeFlow_eq_univ]
  trivial

section SingleTime

variable (t : ℝ) (X : Type) [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- The isolated-time flow is the single-time flow `singleTime 0 ℝ` of `NaturalTopologyExamples`
(the same data). -/
theorem isolatedTimeFlow_eq_singleTime : isolatedTimeFlow = singleTime 0 ℝ :=
  rfl

/-- **The `0`-dimensional regular chart through a point `a` of the single-time flow**
`singleTime t X`, as `isolatedTimeChart`: the chart manifold is `ℝ⁰`, the chart interval is
`{t}`, and the Ricci flow is the constant Euclidean metric. Condition (2) holds since space-time
is discrete; (3) since `ℝ⁰` is a point; (4) and (5) are vacuous since `{t}` has no left-open or
right-open nonempty subinterval. -/
def singleTimeChart (a : X) : (singleTime t X).RegularChart where
  dim := 0
  Carrier := EuclideanSpace ℝ (Fin 0)
  times := {t}
  ordConnected_times := ordConnected_singleton
  times_subset _ h := h
  metric _ := euclideanMetric
  isRicciFlowOn :=
    { locallySmooth := fun c _ d _ _ => metricFamilyLocallySmoothOn_const _ c d
      equation := fun s hs _ _ _ => by
        rw [mem_singleton_iff.mp hs]
        exact hasDerivWithinAt_singleton' _ }
  slice _ _ := a
  isOpenEmbedding := by
    have : DiscreteTopology (singleTime t X).SpaceTime :=
      discreteTopology_iff_isOpen_singleton.mpr fun x =>
        (singleTime t X).isOpen_singleton_of_not_leftAccumulation x
          (not_isLeftAccumulationTime_coe_singleton x.time)
    exact .of_continuous_injective_isOpenMap continuous_of_discreteTopology
      (fun _ _ _ => Subsingleton.elim _ _) fun U _ => isOpen_discrete _
  localIsometry _ p := ⟨univ, univ_mem, fun a' _ b' _ => by
    rw [Subsingleton.elim a' p, Subsingleton.elim b' p, riemannianEDistOf_self]
    exact edist_self (α := X) a⟩
  heat J hJ _ hJl _ _ _ _ c hc := by
    obtain ⟨s, hs, hsc⟩ := hJl c hc
    rw [mem_singleton_iff.mp (hJ hs), mem_singleton_iff.mp (hJ hc)] at hsc
    exact absurd hsc (lt_irrefl _)
  conjugate J hJ _ hJr _ := by
    have hJe : ∀ s ∈ J, False := fun s hs => by
      obtain ⟨r, hr, hsr⟩ := hJr s hs
      rw [mem_singleton_iff.mp (hJ hr), mem_singleton_iff.mp (hJ hs)] at hsr
      exact lt_irrefl _ hsr
    exact ⟨0, fun s hs => (hJe s hs).elim, fun s hs => (hJe s hs).elim,
      fun c hc => (hJe c hc).elim⟩

/-- **Every point of a single-time flow is regular.** -/
theorem regularPart_singleTime_eq_univ : (singleTime t X).regularPart = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨⟨s, hs⟩, a⟩ := x
  obtain rfl : s = t := hs
  exact ⟨singleTimeChart s X a, self_mem_nhdsWithin,
    ((0 : EuclideanSpace ℝ (Fin 0)), ⟨s, mem_singleton s⟩), rfl⟩

/-- **The criterion `secondCountableTopology_regularPart_iff` on the single-time family**: the
regular part of `singleTime t X` is second countable iff the slice `X` is countable. All its
points sit at the time `t`, which is not a left-accumulation time of `{t}`. -/
theorem secondCountableTopology_regularPart_singleTime_iff :
    SecondCountableTopology (singleTime t X).regularPart ↔ Countable X := by
  rw [secondCountableTopology_regularPart_iff]
  let f : X → (singleTime t X).SpaceTime := fun a => ⟨⟨t, rfl⟩, a⟩
  have hinj : Function.Injective f := fun a b h =>
    congrArg (fun x : (singleTime t X).SpaceTime => (show X from x.point)) h
  have hset : {x : (singleTime t X).SpaceTime |
      x ∈ (singleTime t X).regularPart ∧ ¬ IsLeftAccumulationTime ({t} : Set ℝ) x.time} =
      range f := by
    ext ⟨⟨s, hs⟩, a⟩
    obtain rfl : s = t := hs
    simp only [mem_ofPred_eq, mem_range, regularPart_singleTime_eq_univ, mem_univ, true_and]
    exact ⟨fun _ => ⟨a, rfl⟩, fun _ => not_isLeftAccumulationTime_singleton s⟩
  rw [hset]
  constructor
  · intro hc
    have hu : (univ : Set X) ⊆ f ⁻¹' range f := fun a _ => mem_range_self a
    exact Set.countable_univ_iff.mp ((hc.preimage hinj).mono hu)
  · intro _
    exact countable_range f

end SingleTime

end Bamler.MetricFlow

end
