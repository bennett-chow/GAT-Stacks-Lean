/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.EvolvingLocallySmooth
import RicciFlow.Geometry.SuperRicciFlow
import DifferentialGeometry.Geometry.Flow.RicciFlow.Equations.VolumeDensity

/-!
# Smooth Ricci flows

`RicciFlow.Geometry.IsRicciFlowOn g J` is a smooth Ricci flow `(g_t)_{t ∈ J}` on a set of times
`J ⊆ ℝ`:
- `g` is locally smoothly extendible across every compact slab `[c, d] ⊆ J`
  (`MetricFamilyLocallySmoothOn`, the hypothesis of the unconditional evolving Theorem 3.36 of
  Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023), i.e. smooth
  on `M × J` up to the closed ends of `J`;
- `∂_t g = -2 Ric` at every time of `J`, derivatives taken within `J`, with the pinned
  DifferentialGeometry `ricciTensor`. This is the equality case of the repository's
  `IsSuperRicciFlowOn` (`IsRicciFlowOn.isSuperRicciFlowOn`).

DifferentialGeometry's `PDE.RicciFlow.IsSolutionOn` is not used: it states the equation with
`SolutionFamily.ricciAt` instead of `ricciTensor`, bundles further regularity fields (continuity
of the Ricci and Riemann tensors, differentiability of `|Ric|²` and of its gradient) that are
consequences of smoothness, and its smoothness field `MetricFamilySmoothOn` gives only continuity
at closed ends of the time interval. The repository's evolving Theorem 3.36 consumes
`MetricFamilyLocallySmoothOn` and `IsSuperRicciFlowOn`, so the predicate is phrased with them.

## Main results

- `IsRicciFlowOn.isSuperRicciFlowOn`: a smooth Ricci flow is a super Ricci flow;
- `IsRicciFlowOn.mono`: restriction to any smaller set of times;
- `isRicciFlowOn_of_isOpen`: on an open interval of times, closed-slab smoothness
  (`MetricFamilySmoothOn`) and the two-sided equation give a smooth Ricci flow, for any model
  with corners. The local smooth extension is `g` itself
  (`MetricFamilyLocallySmoothOn.of_contMDiffOn`, `contMDiffOn_of_forall_metricFamilySmoothOn`);
- `IsRicciFlowOn.hasDerivAt`: at interior times of `J` the equation holds with two-sided
  derivatives;
- `IsRicciFlowOn.traceTimeDerivMetric_eq`: **the traced equation** `tr_{g_t}(∂_t g_t) = -2 R_{g_t}`
  at interior times of `J`, for the repository's `traceTimeDerivMetric` (the trace
  `tr(G⁻¹ ∂_t G)` of the chart Gram matrix, built with the two-sided `deriv`) and
  DifferentialGeometry's scalar curvature `metricScalarAt`. It is DifferentialGeometry's
  `PDE.RicciFlow.traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow`, whose hypothesis is the
  two-sided equation at the time `t`. At an end of `J` that belongs to `J` the two-sided
  derivative in `traceTimeDerivMetric` need not exist, so interior times are the right scope.

`RicciFlow.Geometry.RicciFlowConjugateHeat` rewrites the conjugate heat equation along a Ricci
flow as Bamler's `□* v = (-∂_t - Δ + R) v = 0`.

The model is arbitrary; Bamler's regular charts (`Bamler.MetricFlow.RegularChart`) use `𝓡 n`.
-/

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure (traceTimeDerivMetric)
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

/-- **Smooth Ricci flow** `(g_t)_{t ∈ J}`: `g` is locally smoothly extendible across every
compact slab of `J` (smooth on `M × J` up to the closed ends of `J`), and `∂_t g = -2 Ric` at
every time of `J`, as bilinear forms, with the time derivative taken within `J`. -/
structure IsRicciFlowOn (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) : Prop where
  /-- Smoothness up to the ends: local smooth extendibility across every compact slab. -/
  locallySmooth : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → MetricFamilyLocallySmoothOn g c d
  /-- The Ricci flow equation `∂_t g = -2 Ric`, derivatives within `J`. -/
  equation : ∀ t ∈ J, ∀ (x : M) (v w : TangentSpace I x),
    HasDerivWithinAt (fun r => (g r).inner x v w) (-2 * ricciTensor (I := I) (g t) x v w) J t

/-- A smooth Ricci flow is a super Ricci flow. -/
theorem IsRicciFlowOn.isSuperRicciFlowOn {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (h : IsRicciFlowOn g J) : IsSuperRicciFlowOn g J :=
  isSuperRicciFlowOn_of_hasDerivWithinAt_eq fun t ht x v => h.equation t ht x v v

/-- A smooth Ricci flow restricts to any smaller set of times `J' ⊆ J`. No openness of `J'` is
needed: derivatives within `J` restrict to derivatives within `J'`. -/
theorem IsRicciFlowOn.mono {g : ℝ → SmoothRiemannianMetric I M} {J J' : Set ℝ}
    (h : IsRicciFlowOn g J) (hJ' : J' ⊆ J) : IsRicciFlowOn g J' where
  locallySmooth c hc d hd hcd := h.locallySmooth c (hJ' hc) d (hJ' hd) hcd
  equation t ht x v w := (h.equation t (hJ' ht) x v w).mono hJ'

/-- **On an open interval of times, closed-slab smoothness and the Ricci flow equation give a
smooth Ricci flow**, for any model. The metric tensor is jointly smooth on the open set `J × M`
(`contMDiffOn_of_forall_metricFamilySmoothOn`), which is a neighbourhood of every compact slab of
`J`, so `g` itself is the local smooth extension (`MetricFamilyLocallySmoothOn.of_contMDiffOn`). -/
theorem isRicciFlowOn_of_isOpen {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hJo : IsOpen J) (hJ : J.OrdConnected)
    (hg : ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
      MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g)
    (heq : ∀ t ∈ J, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (I := I) (g t) x v w) t) :
    IsRicciFlowOn g J where
  locallySmooth _ hc _ hd _ :=
    .of_contMDiffOn (contMDiffOn_of_forall_metricFamilySmoothOn hJo fun c' d' hcd' hsub =>
        hg c' (hsub (left_mem_Icc.mpr hcd'.le)) d' (hsub (right_mem_Icc.mpr hcd'.le)) hcd'.le)
      ((hJo.prod isOpen_univ).mem_nhdsSet.2 (prod_mono (hJ.out hc hd) subset_rfl))
  equation t ht x v w := (heq t ht x v w).hasDerivWithinAt

/-- At a time in the interior of `J`, the Ricci flow equation `∂_t g = -2 Ric` holds with
two-sided derivatives. -/
theorem IsRicciFlowOn.hasDerivAt {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (h : IsRicciFlowOn g J) {t : ℝ} (ht : t ∈ interior J) (x : M) (v w : TangentSpace I x) :
    HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (I := I) (g t) x v w) t :=
  (h.equation t (interior_subset ht) x v w).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)

/-- **The traced Ricci flow equation** `tr_{g_t}(∂_t g_t) = -2 R_{g_t}` at every time in the
interior of `J`: the repository's `traceTimeDerivMetric` (half of it is the rate of the volume
form) is `-2` times the scalar curvature `metricScalarAt`. -/
theorem IsRicciFlowOn.traceTimeDerivMetric_eq {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (h : IsRicciFlowOn g J) {t : ℝ} (ht : t ∈ interior J) (x : M) :
    traceTimeDerivMetric I g t x = -2 * metricScalarAt (g t) x :=
  PDE.RicciFlow.traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g (h.hasDerivAt ht) x

end RicciFlow.Geometry
