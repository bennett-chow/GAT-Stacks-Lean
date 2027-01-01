/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923MapSlice
import RicciFlow.Geometry.RicciFlowSolution
import RicciFlow.Geometry.Metric.Family.OpenPullback
import RicciFlow.Geometry.Metric.Family.JointPullback
import DifferentialGeometry.Topology.Manifold.ULift
import DifferentialGeometry.Geometry.Metric.DistancePullback
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction
import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross

/-!
# The carrier of the chart `φ_∞` of Lemma 9.23: universe lift and Ricci flow

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23 (`Lem_smooth_conv_local`, arXiv v2 `synthflow31-arxiv-2.tex`), the paragraph
after Claim 9.23.8 (l.5969): `φ_∞ : M' × I' → 𝒳^∞` is a regular chart (Definition 9.11). This file
is checkpoint CP-C of the L6 plan (the project notes):
the carrier manifold of that chart and the Ricci flow on it. It proves no claim of the paper; it is
infrastructure (label P).

## The universe gap

The limit manifold of a local flow limit lives in `Type` (`LocalFlowLimit.Q : Type`), so `M'` (an
open subset of the limit domain `L.domain`) does too, while the carrier of a regular chart of a
metric flow over slices in `Type u` must live in `Type u` (`RegularChart.Carrier : Type u`). The
chart therefore uses `ULift.{u} M'`. The manifold structure on `ULift X` is DifferentialGeometry's
(`DifferentialGeometry.Topology.uliftChartedSpace`, a `def`, and `isManifold_ulift`, a theorem),
used here as local instances only, so no global instance is added; the charts of `ULift X` are those
of `X` read through `ULift.down`, and `uliftDiffeomorph I X : X ≃ₘ ULift X` is `ULift.up`. The
topology is Mathlib's `ULift` topology, and `T2Space (ULift X)` and `SigmaCompactSpace (ULift X)`
are Mathlib instances. Consumers write `attribute [local instance] uliftChartedSpace
isManifold_ulift`.

## Main definitions and results

Generic (model-generic; relocation / DifferentialGeometry-exchange candidates):
- `RicciFlow.Geometry.isRicciFlowOn_of_isSolutionOn`: **the bridge from DifferentialGeometry's
  `IsSolutionOn` to the repository's `IsRicciFlowOn`**: a DifferentialGeometry solution over a
  time interval `D` is a smooth Ricci flow on every open interval of regular times of `D`. It is
  the converse direction of `IsRicciFlowOn.isSolutionOn_closed` (`RicciFlowSolution`).
- `IsRicciFlowOn.localPullMetric`: smooth Ricci flows pull back along local diffeomorphisms
  (`localPullMetric`); `IsRicciFlowOn.restrictOpen`: they restrict to open subsets.
- `mfderiv_ulift_down`, `isLocalDiffeomorph_ulift_down`: `ULift.down` is a local diffeomorphism
  with identity differential.
- `uliftMetric g`: the metric `g` of `X` read on `ULift X` (the pull-back along `ULift.down`);
  `uliftMetric_inner` (simp), `inner_mfderiv_ulift_down` (the inner-product hypothesis of the
  heat-equation transfers `isHeatOn_comp_iff` and `isConjugateHeatOn_comp_iff` along `ULift.down`),
  `riemannianEDistOf_uliftMetric` (distances), `riemannianVolumeMeasure_uliftMetric` (volume, for
  the Borel structures) and `isRicciFlowOn_uliftMetric` (Ricci flows).

For local flow limits and realizations:
- `LocalFlowLimit.sigmaCompactSpace_opens`: open subsets of the limit domain are σ-compact.
- `Realization.isRicciFlowOn_limitMetric`: **the limit flow `g'_w = L.limit (w - t(x_∞))` is a
  smooth Ricci flow on the window `(lo, hi)`**, from the DifferentialGeometry solution
  `L.isSolutionOn_limit` on `[(s + t)/2, t]`, shifted by `t(x_∞)` (`isSolutionOn_timeShift`), and
  the bridge; the re-centred window lies in the open window `((s + t)/2, t)`
  (`Realization.sub_time_mem_Ioo`).
- `Realization.isRicciFlowOn_limitMetric_restrictOpen`, `isRicciFlowOn_uliftMetric_limitMetric`:
  the same restricted to an open `U ⊆ L.domain` and lifted to `ULift.{u} U`. With
  `U = D.spaceOpens` (`M'`) the latter is the field `isRicciFlowOn` of the chart `φ_∞`, whose
  metric is `fun w => uliftMetric ((D.limitMetric w).restrictOpen D.spaceOpens)`.

## Deviations from the plan

- The plan proposed a new `ULift` charted-space layer on the template of DifferentialGeometry's
  `Topology/StandardModel`; DifferentialGeometry already has it (`Topology/Manifold/ULift`, all
  universes), so it is reused, not duplicated.
- The realization-specific results are stated for an arbitrary open `U : Opens L.domain`, not only
  for `M' = D.spaceOpens`, so this file does not depend on CP-A (`Lemma923ChartIsometry`, which
  defines `Realization.spaceOpens`). The σ-compactness of `M'` is likewise
  `LocalFlowLimit.sigmaCompactSpace_opens` for every open `U`, a theorem rather than an instance.
-/

open Set Filter Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u

namespace RicciFlow.Geometry

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **Bridge from DifferentialGeometry solutions to smooth Ricci flows.** If the metric family
`g` is a DifferentialGeometry Ricci flow solution (`IsSolutionOn`) over a time interval `D`, then
it is a smooth Ricci flow (`IsRicciFlowOn`) on every open interval `J` of regular times of `D`.

The closed-slab smoothness `MetricFamilySmoothOn` on `[c, d] ⊆ J` comes from the restriction of
the solution to `[c, d]` (`isSolutionOn_timeRestrict`), and the two-sided equation
`∂_t g = -2 Ric` at `t ∈ J` from the variation equation of the solution, whose time derivative is
taken within the carrier of `D`, a neighbourhood of every regular time; then
`isRicciFlowOn_of_isOpen` applies. This is the converse direction of
`IsRicciFlowOn.isSolutionOn_closed`. -/
theorem isRicciFlowOn_of_isSolutionOn {g : ℝ → SmoothRiemannianMetric I M}
    {D : RealTimeInterval} (hS : IsSolutionOn (toSolutionOn g D)) {J : Set ℝ}
    (hJo : IsOpen J) (hJ : J.OrdConnected) (hJD : J ⊆ D.regular) : IsRicciFlowOn g J := by
  refine isRicciFlowOn_of_isOpen hJo hJ (fun c hc d hd hcd => ?_) (fun t ht x v w => ?_)
  · have hsub : Icc c d ⊆ D.regular := (hJ.out hc hd).trans hJD
    exact (isSolutionOn_timeRestrict (D' := RealTimeInterval.closed c d hcd) hS
      (hsub.trans D.regular_subset) (Ioo_subset_Icc_self.trans hsub)).smoothMetric
  · have h := hS.equation ⟨t, hJD ht⟩ x v w
    simp only [RicciAtFamily.toTensorField, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] at h
    exact h.hasDerivAt (D.regular_mem_nhds (hJD ht))

end Bridge

section LocalPull

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

/-- **Smooth Ricci flows pull back along local diffeomorphisms.** If `g` is a smooth Ricci flow on
`N` over the times `T` and `f : M → N` is a local diffeomorphism, then the pulled-back family
`f^* g_r = localPullMetric (g r) f` is a smooth Ricci flow on `M` over `T`.

Local smooth extendibility: on a nondegenerate slab `[c, d]` the joint smoothness of `f^* g` within
`[c, d] × M` is that of `g` pulled back (`jointContMDiffOn_of_pullback_inner`), and it gives local
extensions (`locallySmoothOn_of_jointContMDiffOn_closed`); a degenerate slab is
`metricFamilyLocallySmoothOn_self`. The equation: `(f^* g_r)_x(v, w) = (g_r)_{f x}(df v, df w)` and
`Ric(f^* g_t)_x(v, w) = Ric(g_t)_{f x}(df v, df w)` (`ricciTensor_localPull`). -/
theorem IsRicciFlowOn.localPullMetric {g : ℝ → SmoothRiemannianMetric J N} {T : Set ℝ}
    (h : IsRicciFlowOn g T) (f : M → N) (hf : IsLocalDiffeomorph I J ∞ f) :
    IsRicciFlowOn (fun r => localPullMetric (g r) f hf) T where
  locallySmooth c hc d hd hcd := by
    rcases hcd.lt_or_eq with hlt | rfl
    · exact Metric.Family.locallySmoothOn_of_jointContMDiffOn_closed _ hlt
        (Metric.Family.jointContMDiffOn_of_pullback_inner g (Icc c d)
          (h.locallySmooth c hc d hd hcd).contMDiffOn _ f hf.contMDiff
          fun r _ x v w => localPullMetric_inner (g r) f hf x v w)
    · exact Metric.Family.metricFamilyLocallySmoothOn_self _ c
  equation t ht x v w := by
    simp only [localPullMetric_inner, ricciTensor_localPull]
    exact h.equation t ht (f x) _ _

/-- **Smooth Ricci flows restrict to open subsets**: the pull-back along the inclusion
`U → M` (`localPullMetric_subtype_val`). -/
theorem IsRicciFlowOn.restrictOpen {g : ℝ → SmoothRiemannianMetric I M} {T : Set ℝ}
    (h : IsRicciFlowOn g T) (U : TopologicalSpace.Opens M) :
    IsRicciFlowOn (fun r => (g r).restrictOpen U) T := by
  simpa only [localPullMetric_subtype_val] using
    h.localPullMetric (Subtype.val : U → M) (isLocalDiffeomorph_subtype_val U)

end LocalPull

section ULift

open DifferentialGeometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

attribute [local instance] uliftChartedSpace isManifold_ulift

/-- **`ULift.down` has identity differential** for the charts `uliftChartedSpace` of `ULift X`
(the inverse of DifferentialGeometry's `mfderiv_ulift_up`). -/
theorem mfderiv_ulift_down (x : ULift.{u} X) :
    mfderiv I I ULift.down x = ContinuousLinearMap.id ℝ E := by
  have hd : MDifferentiableAt I I (ULift.down : ULift.{u} X → X) (ULift.up x.down) :=
    (uliftDiffeomorph I X).symm.contMDiff.mdifferentiableAt (by simp)
  have hc := mfderiv_comp (I' := I) (I'' := I) x.down hd
    (hasMFDerivAt_ulift_up I X x.down).mdifferentiableAt
  have hid : (ULift.down ∘ ULift.up : X → X) = id := rfl
  rw [hid, mfderiv_id, mfderiv_ulift_up] at hc
  exact hc.symm

/-- `ULift.down : ULift X → X` is a local diffeomorphism (the inverse of `uliftDiffeomorph`). -/
theorem isLocalDiffeomorph_ulift_down :
    IsLocalDiffeomorph I I ∞ (ULift.down : ULift.{u} X → X) :=
  (uliftDiffeomorph I X).symm.isLocalDiffeomorph

variable [FiniteDimensional ℝ E] [IsManifold I ∞ X] [T2Space X]

/-- **The metric `g` of `X` read on `ULift X`**: the pull-back of `g` along the diffeomorphism
`ULift.down` (`Diffeomorph.pullbackMetricCross`). Its inner product at `x` is that of `g` at
`x.down` (`uliftMetric_inner`). -/
def uliftMetric (g : SmoothRiemannianMetric I X) : SmoothRiemannianMetric I (ULift.{u} X) :=
  Diffeomorph.pullbackMetricCross g (uliftDiffeomorph I X).symm

/-- The inner product of `uliftMetric g` at `x` is that of `g` at `x.down`. -/
@[simp] theorem uliftMetric_inner (g : SmoothRiemannianMetric I X) (x : ULift.{u} X)
    (v w : TangentSpace I x) : (uliftMetric g).inner x v w = g.inner x.down v w := by
  rw [uliftMetric, Diffeomorph.pullbackMetricCross_inner]
  change g.inner x.down (mfderiv I I ULift.down x v) (mfderiv I I ULift.down x w) = _
  rw [mfderiv_ulift_down]
  rfl

/-- `ULift.down` is isometric from `uliftMetric g` to `g`, in the form of the inner-product
hypothesis of the transfers `isHeatOn_comp_iff` and `isConjugateHeatOn_comp_iff`. -/
theorem inner_mfderiv_ulift_down (g : SmoothRiemannianMetric I X) (x : ULift.{u} X)
    (v w : TangentSpace I x) :
    g.inner x.down (mfderiv I I ULift.down x v) (mfderiv I I ULift.down x w) =
      (uliftMetric g).inner x v w := by
  rw [uliftMetric_inner, mfderiv_ulift_down]
  rfl

/-- **Distances of `uliftMetric g`** are those of `g` (`edistOf_pullbackMetricCross`). -/
theorem riemannianEDistOf_uliftMetric (g : SmoothRiemannianMetric I X) (a b : ULift.{u} X) :
    riemannianEDistOf (uliftMetric g) a b = riemannianEDistOf g a.down b.down :=
  Geometry.Metric.edistOf_pullbackMetricCross g _ a b

variable [I.Boundaryless]

/-- **The Riemannian volume measure of `uliftMetric g`** is the push-forward of that of `g` along
`ULift.up` (`riemannianVolumeMeasure_pullback_cross`). Both sides carry the Borel σ-algebras, the
measurable structures of `riemannianVolumeMeasure` and of the conditions of a regular chart
(`borelOf`); `ULift`'s own measurable-space instance is not used. -/
theorem riemannianVolumeMeasure_uliftMetric [SigmaCompactSpace X]
    (g : SmoothRiemannianMetric I X) :
    Integral.Measure.riemannianVolumeMeasure I (ULift.{u} X) (uliftMetric g) =
      @MeasureTheory.Measure.map X (ULift.{u} X) (RicciFlow.Analysis.Heat.SmoothKernel.borelOf X)
        (RicciFlow.Analysis.Heat.SmoothKernel.borelOf (ULift.{u} X)) ULift.up
        (Integral.Measure.riemannianVolumeMeasure I X g) :=
  Integral.Measure.riemannianVolumeMeasure_pullback_cross g (uliftDiffeomorph I X).symm

/-- **Smooth Ricci flows lift to `ULift X`**: if `g` is a smooth Ricci flow on `X` over `T`, then
`uliftMetric ∘ g` is a smooth Ricci flow on `ULift X` over `T` (`IsRicciFlowOn.localPullMetric`
along `ULift.down`). -/
theorem isRicciFlowOn_uliftMetric {g : ℝ → SmoothRiemannianMetric I X} {T : Set ℝ}
    (h : IsRicciFlowOn g T) : IsRicciFlowOn (fun r => uliftMetric.{u} (g r)) T := by
  simpa only [uliftMetric, Diffeomorph.pullbackMetricCross_eq_localPullMetric] using
    h.localPullMetric _ (uliftDiffeomorph I X).symm.isLocalDiffeomorph

end ULift

end RicciFlow.Geometry

namespace RicciFlow.Geometry.LocalFlowLimitAdapter.LocalFlowLimit

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t}

/-- **Open subsets of the limit domain are σ-compact**: they are second countable and, as
manifolds modelled on the finite-dimensional `E`, locally compact. With `U = M'` this is the
σ-compactness of the carrier of the chart `φ_∞` (through the Mathlib instance for `ULift`). -/
theorem sigmaCompactSpace_opens (L : LocalFlowLimit g y hst r R)
    (U : TopologicalSpace.Opens L.domain) : SigmaCompactSpace U := by
  have : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  infer_instance

end RicciFlow.Geometry.LocalFlowLimitAdapter.LocalFlowLimit

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map

open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open DifferentialGeometry.Topology

universe v w

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

namespace Realization

/-- **The limit flow is a smooth Ricci flow on the window**: `g'_w = L.limit (w - t(x_∞))` is a
smooth Ricci flow (`IsRicciFlowOn`) on the limit domain over `(lo, hi)`. The limit flow is a
DifferentialGeometry solution on `[(s + t)/2, t]` (`LocalFlowLimit.isSolutionOn_limit`); shifted by
`t(x_∞)` (`isSolutionOn_timeShift`) its regular times contain the window, since the re-centred
window lies in `((s + t)/2, t)` (`sub_time_mem_Ioo`); then the bridge
`isRicciFlowOn_of_isSolutionOn` applies. -/
theorem isRicciFlowOn_limitMetric (D : Realization P C J H L τ xInf xs) :
    IsRicciFlowOn D.limitMetric (Ioo D.lo D.hi) := by
  have hS := isSolutionOn_timeShift L.isSolutionOn_limit (-(xInf.time : ℝ))
  have h := isRicciFlowOn_of_isSolutionOn (g := fun w => L.limit (w + -(xInf.time : ℝ))) hS
    isOpen_Ioo ordConnected_Ioo fun w hw => by
      have hw' := D.sub_time_mem_Ioo hw
      rw [sub_eq_add_neg] at hw'
      exact hw'
  change IsRicciFlowOn (fun w => L.limit (w - (xInf.time : ℝ))) _
  simpa only [sub_eq_add_neg] using h

/-- The limit flow restricted to an open subset `U` of the limit domain (for `U = M'`, the metric
`g'|M'` of the chart `φ_∞`) is a smooth Ricci flow on the window. -/
theorem isRicciFlowOn_limitMetric_restrictOpen (D : Realization P C J H L τ xInf xs)
    (U : TopologicalSpace.Opens L.domain) :
    IsRicciFlowOn (fun w => (D.limitMetric w).restrictOpen U) (Ioo D.lo D.hi) :=
  D.isRicciFlowOn_limitMetric.restrictOpen U

attribute [local instance] uliftChartedSpace isManifold_ulift

/-- **The Ricci flow of the chart `φ_∞`**: the limit flow restricted to an open `U` of the limit
domain and lifted to `ULift.{u} U` is a smooth Ricci flow on the window. For `U = M'`
(`D.spaceOpens`) this is the field `isRicciFlowOn` of the chart, whose carrier is
`ULift.{u} M' : Type u` and whose metric is
`w ↦ uliftMetric ((D.limitMetric w).restrictOpen M')`. -/
theorem isRicciFlowOn_uliftMetric_limitMetric (D : Realization P C J H L τ xInf xs)
    (U : TopologicalSpace.Opens L.domain) :
    IsRicciFlowOn (fun w => uliftMetric.{u} ((D.limitMetric w).restrictOpen U))
      (Ioo D.lo D.hi) :=
  isRicciFlowOn_uliftMetric (D.isRicciFlowOn_limitMetric_restrictOpen U)

end Realization

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map

end
