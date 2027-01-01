/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ClosedSliceRestriction
import RicciFlow.Bamler.MetricFlow.ClosedSliceContinuity
import RicciFlow.Bamler.MetricFlow.Concentration
import RicciFlow.Bamler.MetricFlow.TimeContinuity
import RicciFlow.MeasureTheory.MetricVariance.Isometry

/-!
# Branches of a metric flow

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, the
construction preceding Theorem 3.37 (arXiv 2008.09298v2, before `Thm_sing_flow_to_met_flow`).
For a singular Ricci flow `𝓜` the source chooses a *branch* `𝓜' ⊆ 𝓜`, one connected component
of every time slice, and uses that the heat kernel based at a point of the branch vanishes off
the branch at every earlier time: `K(x; ·) = 0` on `𝓜_s \ 𝓜'_s`. It then defines the conjugate
heat kernel measures `ν_{x;s}` of the branch as probability measures carried by `𝓜'_s`.

This file formalizes that branch step abstractly, for an arbitrary metric flow `F` in place of
the flow of `𝓜` and arbitrary closed subsets `S t` of its slices in place of `𝓜'_t`. The
hypothesis `IsBackwardInvariant`, the analogue of `K(x; ·) = 0` off the branch, says that every
strictly backward kernel based in `S t` gives full mass to `S s`. Then:

* `branchFlow`: the slices `S t` with the inherited distances and the restricted backward
  kernels form a metric flow. The Gaussian regularization law (Definition 3.1(6)) passes to the
  branch by McShane extension of the Lipschitz test functions (in `restrictCarriedSlices`).
* `branchFlow_map_kernel`: the branch kernels are the original kernels.
* `IsHConcentrated.branchFlow`: `H`-concentration (Definition 3.23) passes to the branch.
* `IsTimeContinuousAt.branchFlow`, `IsPastContinuousAt.branchFlow`,
  `IsFutureContinuousAt.branchFlow`: time continuity (Definition 4.7) passes to the branch, the
  analogue of the clause "`𝒳` is future continuous" of Theorem 3.37.

This is an abstract analogue of one step of the source's sketch, NOT Theorem 3.37: no singular
Ricci flow, heat kernel, metric completion, Gaussian law or `H₃`-concentration of a singular
flow is constructed here (none exists in the repository). Nor is `branchFlow` a reduction of
Theorem 3.37: after a neckpinch the unbranched slices `𝓜_t` contain points at infinite distance
from each other, so they do not form a `MetricFlow`, and the hypothesis "`F` is a metric flow"
of `branchFlow` is unavailable in the singular setting.

`branchFlow` is the restriction engine `restrictCarriedSlices` of `ClosedSliceRestriction`
applied to the branch slices: backward invariance is the hypothesis of that engine in another form
(`isBackwardInvariant_iff_ae_mem`), and the two constructions agree definitionally
(`branchFlow_eq_restrictCarriedSlices`, `restrictCarriedSlices_eq_branchFlow`). The kernel,
variance, concentration and continuity statements below are those of the engine. The support
restriction `restrictClosedSlices` (closed slices containing every backward support) is the special
case of a branch: every family of closed slices containing the supports is backward invariant
(`isBackwardInvariant_of_sliceSupport_subset`) and the two constructions agree definitionally
(`restrictClosedSlices_eq_branchFlow`).
-/

open MeasureTheory ProbabilityTheory Set Function Filter Metric
open scoped ENNReal NNReal Topology

universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ} (F : MetricFlow.{u} I)

/-- The branch condition, the abstract form of `K(x; ·) = 0` on `𝓜_s \ 𝓜'_s` before journal
Theorem 3.37: every strictly backward kernel based at a point of `S t` gives full mass to
`S s`. -/
def IsBackwardInvariant (S : ∀ t : I, Set (F.Slice t)) : Prop :=
  ∀ (s t : I) (hst : s < t) (x : F.Slice t), x ∈ S t →
    ∀ᵐ y ∂F.kernel s t hst.le x, y ∈ S s

variable (S : ∀ t : I, Set (F.Slice t)) (hS : ∀ t, IsClosed (S t))
variable (hB : F.IsBackwardInvariant S)

/-- Backward invariance is the hypothesis of `restrictCarriedSlices`: the two forms differ only in
quantifying over the points of `S t` as elements of `𝒳_t` or of the subtype. -/
theorem isBackwardInvariant_iff_ae_mem :
    F.IsBackwardInvariant S ↔
      ∀ (s t : I) (hst : s < t) (x : S t), ∀ᵐ y ∂F.kernel s t hst.le x.val, y ∈ S s :=
  ⟨fun h s t hst x => h s t hst x.val x.property, fun h s t hst x hx => h s t hst ⟨x, hx⟩⟩

/-- **The branch of a metric flow** (abstract form of the construction before journal
Theorem 3.37). Closed slices `S t` that are backward invariant under the conjugate heat kernels,
with the inherited distances and the restricted kernels, form a metric flow. This is the
restriction engine `restrictCarriedSlices` (`branchFlow_eq_restrictCarriedSlices`). -/
noncomputable def branchFlow : MetricFlow.{u} I :=
  F.restrictCarriedSlices S hS ((F.isBackwardInvariant_iff_ae_mem S).mp hB)

/-- **`branchFlow` is definitionally `restrictCarriedSlices`.** -/
theorem branchFlow_eq_restrictCarriedSlices :
    F.branchFlow S hS hB =
      F.restrictCarriedSlices S hS ((F.isBackwardInvariant_iff_ae_mem S).mp hB) :=
  rfl

/-- **`restrictCarriedSlices` is definitionally `branchFlow`**, for the backward-invariant form of
its hypothesis. -/
theorem restrictCarriedSlices_eq_branchFlow
    (hAE : ∀ (s t : I) (hst : s < t) (x : S t), ∀ᵐ y ∂F.kernel s t hst.le x.val, y ∈ S s) :
    F.restrictCarriedSlices S hS hAE =
      F.branchFlow S hS ((F.isBackwardInvariant_iff_ae_mem S).mpr hAE) :=
  rfl

/-- The inclusion of a branch slice preserves every distance. -/
theorem branchFlow_isometry (t : I) :
    Isometry (fun x : (F.branchFlow S hS hB).Slice t => (x.val : F.Slice t)) :=
  isometry_subtype_coe

include hS in
/-- The inclusion of a branch slice is a measurable embedding. -/
theorem branchFlow_measurableEmbedding (t : I) :
    MeasurableEmbedding (fun x : (F.branchFlow S hS hB).Slice t => (x.val : F.Slice t)) :=
  MeasurableEmbedding.subtype_coe (hS t).measurableSet

/-- The branch conjugate heat kernels are the original ones: `ν_{x;s}` is carried by `S s`. -/
theorem branchFlow_map_kernel (s t : I) (hst : s ≤ t) (x : (F.branchFlow S hS hB).Slice t) :
    ((F.branchFlow S hS hB).kernel s t hst x).map Subtype.val = F.kernel s t hst x.val :=
  F.restrictCarriedSlices_map_kernel S hS _ s t hst x

/-- Branch kernels evaluated on a measurable set are the original kernels on its image. -/
theorem branchFlow_kernel_apply (s t : I) (hst : s ≤ t) (x : (F.branchFlow S hS hB).Slice t)
    {A : Set (F.Slice s)} (hA : MeasurableSet A) :
    (F.branchFlow S hS hB).kernel s t hst x (Subtype.val ⁻¹' A) = F.kernel s t hst x.val A := by
  rw [← F.branchFlow_map_kernel S hS hB s t hst x]
  exact (Measure.map_apply measurable_subtype_coe hA).symm

/-- The branch preserves the extended variance of every pair of backward rows. -/
theorem branchFlow_metricVariance (s t : I) (hst : s ≤ t)
    (x y : (F.branchFlow S hS hB).Slice t) :
    metricVariance ((F.branchFlow S hS hB).kernel s t hst x)
        ((F.branchFlow S hS hB).kernel s t hst y) =
      metricVariance (F.kernel s t hst x.val) (F.kernel s t hst y.val) :=
  F.restrictCarriedSlices_metricVariance S hS _ s t hst x y

/-- The branch kernel is the point mass at a branch point whenever the original kernel is the
point mass there. -/
theorem branchFlow_kernel_eq_dirac (s t : I) (hst : s ≤ t) (x : (F.branchFlow S hS hB).Slice t)
    (y : (F.branchFlow S hS hB).Slice s) (h : F.kernel s t hst x.val = Measure.dirac y.val) :
    (F.branchFlow S hS hB).kernel s t hst x = Measure.dirac y := by
  apply (MeasurableEmbedding.subtype_coe (hS s).measurableSet).map_injective
  exact (F.branchFlow_map_kernel S hS hB s t hst x).trans
    (h.trans (Measure.map_dirac' measurable_subtype_coe y).symm)

/-- Inclusion commutes with the evolution of an arbitrary measure on a branch slice. -/
theorem branchFlow_map_comp (s t : I) (hst : s ≤ t)
    (μ : Measure ((F.branchFlow S hS hB).Slice t)) :
    ((F.branchFlow S hS hB).kernel s t hst ∘ₘ μ).map Subtype.val =
      F.kernel s t hst ∘ₘ μ.map Subtype.val :=
  F.restrictCarriedSlices_map_comp S hS _ s t hst μ

variable {F S hS hB} in
/-- `H`-concentration passes to every branch, with the same `H`. -/
theorem IsHConcentrated.branchFlow {H : ℝ≥0} (hF : F.IsHConcentrated H) :
    (F.branchFlow S hS hB).IsHConcentrated H :=
  hF.restrictCarriedSlices S hS _

/-! ### Time continuity of a branch -/

/-- Inclusion transports conjugate heat flows of a branch, on any common time subdomain, to
conjugate heat flows of the original flow. -/
noncomputable def branchFlowMapConjugateHeatFlow {J : Set ℝ} (hJI : J ⊆ I)
    (μ : ((F.branchFlow S hS hB).restrict hJI).ConjugateHeatFlow) :
    (F.restrict hJI).ConjugateHeatFlow :=
  F.restrictCarriedSlicesMapConjugateHeatFlow S hS _ hJI μ

/-- The transported probabilities are the subtype pushforwards. -/
theorem branchFlowMapConjugateHeatFlow_probability {J : Set ℝ} (hJI : J ⊆ I)
    (μ : ((F.branchFlow S hS hB).restrict hJI).ConjugateHeatFlow) (t : J) :
    (F.branchFlowMapConjugateHeatFlow S hS hB hJI μ).probability t =
      (μ.probability t).map Subtype.val := rfl

/-- Time continuity on any smaller time domain passes to the branch. -/
theorem IsTimeContinuousAt.branchFlow_restrict {J : Set ℝ} (hJI : J ⊆ I) (t₀ : J)
    (hF : (F.restrict hJI).IsTimeContinuousAt t₀) :
    ((F.branchFlow S hS hB).restrict hJI).IsTimeContinuousAt t₀ :=
  IsTimeContinuousAt.restrictCarriedSlices_restrict F S hS _ hJI t₀ hF

/-- Time continuity passes to every branch. -/
theorem IsTimeContinuousAt.branchFlow (t₀ : I) (hF : F.IsTimeContinuousAt t₀) :
    (F.branchFlow S hS hB).IsTimeContinuousAt t₀ :=
  IsTimeContinuousAt.restrictCarriedSlices F S hS _ t₀ hF

/-- Past continuity passes to every branch. -/
theorem IsPastContinuousAt.branchFlow (t₀ : I) (hF : F.IsPastContinuousAt t₀) :
    (F.branchFlow S hS hB).IsPastContinuousAt t₀ :=
  IsPastContinuousAt.restrictCarriedSlices F S hS _ t₀ hF

/-- Future continuity passes to every branch: the analogue of the clause "`𝒳` is future
continuous" of journal Theorem 3.37. -/
theorem IsFutureContinuousAt.branchFlow (t₀ : I) (hF : F.IsFutureContinuousAt t₀) :
    (F.branchFlow S hS hB).IsFutureContinuousAt t₀ :=
  IsFutureContinuousAt.restrictCarriedSlices F S hS _ t₀ hF

/-! ### Support restrictions are branches -/

/-- Closed slices containing every backward support are backward invariant. -/
theorem isBackwardInvariant_of_sliceSupport_subset (hSupport : ∀ t, F.sliceSupport t ⊆ S t) :
    F.IsBackwardInvariant S := by
  intro s t hst x _
  filter_upwards [mem_ae_iff.mpr (F.kernel_sliceSupport_compl s t hst x)] with y hy
  exact hSupport s hy

/-- The support restriction `restrictClosedSlices` is the branch of the same closed slices. -/
theorem restrictClosedSlices_eq_branchFlow (hSupport : ∀ t, F.sliceSupport t ⊆ S t) :
    F.restrictClosedSlices S hS hSupport =
      F.branchFlow S hS (F.isBackwardInvariant_of_sliceSupport_subset S hSupport) :=
  rfl


/-! ### Pointed slice families -/

section Pointed

variable {F} (b : ∀ t, F.Slice t) (A : Set ℝ)

/-- The slice family that keeps the whole slice at the times of `A` and only the base point
`b t` at the other times. -/
def pointedSliceSet (t : I) : Set (F.Slice t) := {y | (t : ℝ) ∈ A ∨ y = b t}

/-- At a time of `A` the pointed slice is the whole slice. -/
theorem pointedSliceSet_of_mem {t : I} (ht : (t : ℝ) ∈ A) : pointedSliceSet b A t = univ :=
  eq_univ_of_forall fun _ => Or.inl ht

/-- At a time outside `A` the pointed slice is the base point. -/
theorem pointedSliceSet_of_notMem {t : I} (ht : (t : ℝ) ∉ A) :
    pointedSliceSet b A t = {b t} := by
  ext y
  simp [pointedSliceSet, ht]

/-- The base point lies in every pointed slice. -/
theorem base_mem_pointedSliceSet (t : I) : b t ∈ pointedSliceSet b A t := Or.inr rfl

/-- Every pointed slice is closed. -/
theorem isClosed_pointedSliceSet (t : I) : IsClosed (pointedSliceSet b A t) := by
  by_cases ht : (t : ℝ) ∈ A
  · rw [pointedSliceSet_of_mem b A ht]
    exact isClosed_univ
  · rw [pointedSliceSet_of_notMem b A ht]
    exact isClosed_singleton

/-- Outside `A` a pointed slice has at most one point. -/
theorem subsingleton_pointedSliceSet {t : I} (ht : (t : ℝ) ∉ A) :
    Subsingleton (pointedSliceSet b A t) := by
  refine ⟨fun x y => Subtype.ext ?_⟩
  exact (x.property.resolve_left ht).trans (y.property.resolve_left ht).symm

end Pointed

end Bamler.MetricFlow
