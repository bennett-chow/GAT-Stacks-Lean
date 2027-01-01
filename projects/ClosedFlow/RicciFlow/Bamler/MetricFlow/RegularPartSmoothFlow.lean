/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPart
import RicciFlow.Bamler.MetricFlow.SmoothFlowEvolvingUnconditional

/-!
# Every point of the metric flow of a smooth Ricci flow is regular

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9
introduction: "In the special case in which `𝒳` is given by a classical, smooth Ricci flow
`(M, (g_t)_{t ∈ I})` over a left-open time-interval `I`, we have `R = 𝒳`". This is the witness
that journal Definition 9.11 is not vacuous on actual smooth flows.

Setting: `M` is a compact connected boundaryless manifold of dimension `n ≥ 1`, modelled on
`𝓡 n`; `J` is an interval without least element (left-open, for example open); `g` is a smooth
Ricci flow on `J` (`RicciFlow.Geometry.IsRicciFlowOn`). A Ricci flow is a super Ricci flow, so
the evolving metric flow `evolvingMetricFlowOfSuperRicciFlowOn` of journal Theorem 3.36 exists.

The identity chart `M × J → 𝒳`, `(y, t) ↦ (t, y)`, is a regular chart (`evolvingRegularChart`):
- (2) is the last assertion of Theorem 3.36 over `J` (`evolvingIntervalSpaceTimeHomeomorph`):
  the natural topology is the product topology, since every time of a left-open `J` is a
  left-accumulation time;
- (3) holds with equality everywhere: the slice distance is the length distance of `g_t`;
- (4) and (5) are the heat-flow and conjugate-heat-flow correspondences of Theorem 3.36 over the
  subinterval `Ĩ ⊆ J`; the restriction of the flow over `J` to `Ĩ` is definitionally the flow over
  `Ĩ`. Boundedness of the heat flow is not needed.

The heat kernel used to build the flow is arbitrary (`hK`); the corollaries
`regularPart_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ_of_isRicciFlowOn` and
`..._of_isOpen` use the heat kernel produced by the compact evolving heat-kernel theorem
(`heatKernelOverOfLocallySmooth`), so no analytic hypothesis remains. The model `𝓡 n` is the
model of regular charts; every smooth `n`-manifold has such an atlas.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bamler.SmoothFlow

universe u

variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric (𝓡 n) M} {K : KernelFunction M} {J : Set ℝ}

/-- The model `ℝⁿ`, `n ≥ 1`, has positive dimension. -/
private theorem neZero_finrank_euclideanSpace :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

attribute [local instance] neZero_finrank_euclideanSpace borelOf

section Chart

variable (hJ : J.OrdConnected) (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t) (hrf : IsRicciFlowOn g J)
  (hg : ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d, MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g)
  (hK : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsEvolvingHeatKernel g c d K)
  (hsrf : IsSuperRicciFlowOn g (interior J))

/-- The evolving metric flow over `J`, in this file. -/
local notation "𝓕" => evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf

/-- **The identity chart of a smooth Ricci flow is a regular chart** (journal Definition 9.11):
`M × J → 𝒳`, `(y, t) ↦ (t, y)`, with the Ricci flow `g` itself. -/
def evolvingRegularChart : (𝓕).RegularChart where
  dim := n
  Carrier := M
  times := J
  ordConnected_times := hJ
  times_subset := subset_rfl
  metric := g
  isRicciFlowOn := hrf
  slice _ y := y
  isOpenEmbedding :=
    (evolvingIntervalSpaceTimeHomeomorphOfExistsLT hJ hg hK hsrf hJl).symm.isOpenEmbedding
  localIsometry _ _ := ⟨univ, univ_mem, fun _ _ _ _ => rfl⟩
  heat J' hJ' hJ'c hJ'l u _ v hv c hc d hd hcd := by
    obtain ⟨s, hs, hsc⟩ := hJ'l c hc
    exact isHeatOn_heatFlow_evolvingMetricFlowOfSuperRicciFlowOn (hJ := hJ'c)
      (hg := fun c hc d hd hcd => hg c (hJ' hc) d (hJ' hd) hcd)
      (hK := fun c hc d hd hcd => hK c (hJ' hc) d (hJ' hd) hcd)
      (hsrf := hsrf.mono (interior_mono hJ')) u ⟨s, hs⟩ hsc hcd hd
      fun t ht => funext fun y => hv t ht y
  conjugate J' hJ' hJ'c hJ'r μ := by
    obtain ⟨v, hv0, hvμ, hveq⟩ :=
      (exists_conjugateHeatFlow_evolvingMetricFlowOfSuperRicciFlowOn_iff hJ'c
        (fun c hc d hd hcd => hg c (hJ' hc) d (hJ' hd) hcd)
        (fun c hc d hd hcd => hK c (hJ' hc) d (hJ' hd) hcd) (hsrf.mono (interior_mono hJ'))
        hJ'r fun t => μ.probability t).mp ⟨μ, fun _ => rfl⟩
    refine ⟨v, hv0, fun t ht => ?_, hveq⟩
    exact (Measure.comap_id _).trans (hvμ ⟨t, ht⟩)

include hJl hrf

@[simp] theorem evolvingRegularChart_toSpaceTime (p : M × J) :
    (evolvingRegularChart hJ hJl hrf hg hK hsrf).toSpaceTime p = ⟨p.2, p.1⟩ :=
  rfl

/-- **`R = 𝒳` for a smooth Ricci flow over a left-open interval** (journal Section 9
introduction), for the metric flow of any heat kernel of `g`: every point is regular, through
the identity chart. -/
theorem isRegularPoint_evolvingMetricFlowOfSuperRicciFlowOn (x : (𝓕).SpaceTime) :
    (𝓕).IsRegularPoint x :=
  ⟨evolvingRegularChart hJ hJl hrf hg hK hsrf, self_mem_nhdsWithin, (x.point, x.time), rfl⟩

/-- Every point of the metric flow of a smooth Ricci flow on an `n`-manifold has a regular chart
of dimension `n`. -/
theorem hasLocalDimension_evolvingMetricFlowOfSuperRicciFlowOn (x : (𝓕).SpaceTime) :
    (𝓕).HasLocalDimension x n :=
  ⟨evolvingRegularChart hJ hJl hrf hg hK hsrf, rfl, self_mem_nhdsWithin, (x.point, x.time), rfl⟩

/-- **`R = 𝒳`**: the regular part of the metric flow of a smooth Ricci flow over a left-open
interval is everything, and the singular part is empty. -/
theorem regularPart_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ : (𝓕).regularPart = univ :=
  eq_univ_of_forall (isRegularPoint_evolvingMetricFlowOfSuperRicciFlowOn hJ hJl hrf hg hK hsrf)

theorem singularPart_evolvingMetricFlowOfSuperRicciFlowOn_eq_empty : (𝓕).singularPart = ∅ := by
  rw [singularPart, regularPart_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ hJ hJl hrf hg hK hsrf,
    compl_univ]

end Chart

/-- **`R = 𝒳` for a smooth Ricci flow over a left-open interval, unconditional.** Let `g` be a
smooth Ricci flow over an interval `J` without least element on a compact connected
boundaryless `n`-manifold, `n ≥ 1`. The metric flow of journal Theorem 3.36 built from the heat
kernel of the compact evolving heat-kernel theorem has every point regular. -/
theorem regularPart_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ_of_isRicciFlowOn
    (hJ : J.OrdConnected) (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t) (hrf : IsRicciFlowOn g J) :
    (evolvingMetricFlowOfSuperRicciFlowOn hJ
      (metricFamilySmoothOn_of_forall_locallySmooth hrf.locallySmooth)
      (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hJ hrf.locallySmooth)
      (hrf.isSuperRicciFlowOn.mono interior_subset)).regularPart = univ :=
  regularPart_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ hJ hJl hrf _ _ _

/-- **`R = 𝒳` for a smooth Ricci flow over an open interval, from closed-slab smoothness**
(the hypotheses of the `_of_isOpen` form of journal Theorem 3.36). Let `g` be smooth on every
compact slab of the open interval `J`, with `∂_t g = -2 Ric` on `J`, on a compact connected
boundaryless `n`-manifold, `n ≥ 1`. The metric flow of the chosen heat kernel has every point
regular. -/
theorem regularPart_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ_of_isOpen
    (hJ : J.OrdConnected) (hJo : IsOpen J)
    (hg : ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
      MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g)
    (heq : ∀ t ∈ J, ∀ (x : M) (v w : TangentSpace (𝓡 n) x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (I := 𝓡 n) (g t) x v w) t) :
    (evolvingMetricFlowOfSuperRicciFlowOn hJ hg
      (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hJ
        (forall_metricFamilyLocallySmoothOn_of_isOpen hJo hJ hg))
      ((isRicciFlowOn_of_isOpen hJo hJ hg heq).isSuperRicciFlowOn.mono
        interior_subset)).regularPart = univ := by
  refine regularPart_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ hJ (fun t ht => ?_)
    (isRicciFlowOn_of_isOpen hJo hJ hg heq) _ _ _
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJo t ht
  exact ⟨t - ε / 2, hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith),
    by linarith⟩

end Bamler.SmoothFlow

end
