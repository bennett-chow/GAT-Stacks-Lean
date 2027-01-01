/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelTwoVariableDef
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelExamples

/-!
# Non-vacuity: the heat kernel of a smooth Ricci flow in two variables

For a smooth Ricci flow `(M, (g_t)_{t ∈ J})` on a compact connected boundaryless `n`-manifold,
`n ≥ 1`, over a left-open interval `J`, viewed as a metric flow with a heat kernel `K`
(`evolvingMetricFlowOfSuperRicciFlowOn`, IC-30's examples), the regular part is everything and
the heat kernel on the regular part is the classical kernel
(`regularPartHeatKernel_evolvingMetricFlowOfSuperRicciFlowOn`). Here the last two sentences of
Theorem 9.12(f) are specialized to this flow:

- `exists_heatFlow_kernel_evolvingMetricFlowOfSuperRicciFlowOn`: for every `y`, the classical
  `K(·, ·; y)` is a heat flow of the metric flow (journal Definition 3.8) after `𝔱(y)`;
- `contMDiffOn_kernel_evolvingMetricFlowOfSuperRicciFlowOn`: in the identity chart, joint
  smoothness reads: `((t, p), (s, q)) ↦ K(p, t; q, s)` is `C^∞` on `{s < t < T}`, and this
  domain is not empty (`exists_mem_jointDomain_evolvingMetricFlowOfSuperRicciFlowOn`);
- `isRegularPartHeatKernelTwoVariable_evolvingMetricFlowOfSuperRicciFlowOn_of_isRicciFlowOn`:
  the unconditional instance (the heat kernel produced by the compact evolving heat-kernel
  theorem) has all assertions of Theorem 9.12(f).
-/

open Set Filter MeasureTheory Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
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
private theorem neZero_finrank_euclideanSpace_twoVariable :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

attribute [local instance] neZero_finrank_euclideanSpace_twoVariable borelOf

section Chart

variable (hJ : J.OrdConnected) (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t) (hrf : IsRicciFlowOn g J)
  (hg : ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d, MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g)
  (hK : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsEvolvingHeatKernel g c d K)
  (hsrf : IsSuperRicciFlowOn g (interior J))

/-- The evolving metric flow over `J`, in this file. -/
local notation "𝓕" => evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf

include hJl hrf in
/-- **The classical heat kernel is a heat flow of the metric flow in its first variable**: for
every `y`, some heat flow over `J ∩ (𝔱(y), ∞)` (journal Definition 3.8) has the values
`K(z, t; y)` (journal Theorem 9.12(f), last sentence, for this flow). -/
theorem exists_heatFlow_kernel_evolvingMetricFlowOfSuperRicciFlowOn (y : (𝓕).SpaceTime) :
    ∃ u : ((𝓕).restrict (inter_subset_left : J ∩ Ioi (y.time : ℝ) ⊆ J)).HeatFlow,
      ∀ t z, u.value t z = K z t y.point y.time := by
  obtain ⟨u, hu⟩ := exists_heatFlow_regularPartHeatKernel_left hJ hJl
    (isRegularPoint_evolvingMetricFlowOfSuperRicciFlowOn hJ hJl hrf hg hK hsrf y)
  exact ⟨u, fun t z => (hu t z).trans
    (regularPartHeatKernel_evolvingMetricFlowOfSuperRicciFlowOn hJ hJl hrf hg hK hsrf _ y t.2.2)⟩

include hJ hJl hrf hg hK hsrf in
/-- **Joint smoothness in the identity chart** (journal Theorem 9.12(f), for this flow): for
every `T ∈ J`, `((t, p), (s, q)) ↦ K(p, t; q, s)` is `C^∞` on `{s, t ∈ J, s < t < T}`. -/
theorem contMDiffOn_kernel_evolvingMetricFlowOfSuperRicciFlowOn {T : ℝ} (hT : T ∈ J) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod (𝓡 n)).prod (𝓘(ℝ, ℝ).prod (𝓡 n))) 𝓘(ℝ, ℝ) ∞
      (fun q : (ℝ × M) × (ℝ × M) => K q.1.2 q.1.1 q.2.2 q.2.1)
      {q | q.1.1 ∈ J ∧ q.2.1 ∈ J ∧ q.2.1 < q.1.1 ∧ q.1.1 < T} := by
  have h := contMDiffOn_regularPartHeatKernel_chartProd hJ hJl
    (evolvingRegularChart hJ hJl hrf hg hK hsrf) (evolvingRegularChart hJ hJl hrf hg hK hsrf) hT
  refine (h.mono fun q hq => ⟨⟨hq.1, self_mem_nhdsWithin⟩, ⟨hq.2.1, self_mem_nhdsWithin⟩,
    hq.2.2.1, hq.2.2.2⟩).congr ?_
  rintro ⟨⟨t, p⟩, ⟨s, q⟩⟩ ⟨ht, hs, hst, -⟩
  change K p t q s = (evolvingRegularChart hJ hJl hrf hg hK hsrf).chartValue
    (fun x => (evolvingRegularChart hJ hJl hrf hg hK hsrf).chartValue
      ((𝓕).regularPartHeatKernel x) s q) t p
  rw [RegularChart.chartValue_of_mem _ _ ht, RegularChart.chartValue_of_mem _ _ hs]
  exact (regularPartHeatKernel_evolvingMetricFlowOfSuperRicciFlowOn hJ hJl hrf hg hK hsrf
    ⟨⟨t, ht⟩, p⟩ ⟨⟨s, hs⟩, q⟩ hst).symm

include hJl hrf in
/-- The domain of joint smoothness in the identity chart is not empty: for every `T ∈ J` and
`p, q ∈ M` some `s < t < T` in `J` give a point `((t, p), (s, q))` of it, where moreover the
heat kernel of the metric flow is the classical kernel. -/
theorem exists_mem_jointDomain_evolvingMetricFlowOfSuperRicciFlowOn {T : ℝ} (hT : T ∈ J)
    (p q : M) : ∃ s t : ℝ, ∃ (hs : s ∈ J) (ht : t ∈ J), s < t ∧ t < T ∧
      (𝓕).regularPartHeatKernel ⟨⟨t, ht⟩, p⟩ ⟨⟨s, hs⟩, q⟩ = K p t q s := by
  obtain ⟨t, ht, htT⟩ := hJl T hT
  obtain ⟨s, hs, hst⟩ := hJl t ht
  exact ⟨s, t, hs, ht, hst, htT,
    regularPartHeatKernel_evolvingMetricFlowOfSuperRicciFlowOn hJ hJl hrf hg hK hsrf _ _ hst⟩

end Chart

/-- **Unconditional non-vacuity of the full Theorem 9.12(f).** For a smooth Ricci flow over an
interval `J` without least element on a compact connected boundaryless `n`-manifold, `n ≥ 1`, the
metric flow built from the compact evolving heat kernel satisfies all assertions of Theorem
9.12(f) (`IsRegularPartHeatKernelTwoVariable`) with `regularPartHeatKernel`, whose values on the
domain are those of the classical kernel. -/
theorem isRegularPartHeatKernelTwoVariable_evolvingMetricFlowOfSuperRicciFlowOn_of_isRicciFlowOn
    (hJ : J.OrdConnected) (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t) (hrf : IsRicciFlowOn g J) :
    IsRegularPartHeatKernelTwoVariable (evolvingMetricFlowOfSuperRicciFlowOn hJ
      (metricFamilySmoothOn_of_forall_locallySmooth hrf.locallySmooth)
      (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hJ hrf.locallySmooth)
      (hrf.isSuperRicciFlowOn.mono interior_subset))
      (evolvingMetricFlowOfSuperRicciFlowOn hJ
        (metricFamilySmoothOn_of_forall_locallySmooth hrf.locallySmooth)
        (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hJ hrf.locallySmooth)
        (hrf.isSuperRicciFlowOn.mono interior_subset)).regularPartHeatKernel ∧
    ∀ x y : (evolvingMetricFlowOfSuperRicciFlowOn hJ
      (metricFamilySmoothOn_of_forall_locallySmooth hrf.locallySmooth)
      (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hJ hrf.locallySmooth)
      (hrf.isSuperRicciFlowOn.mono interior_subset)).SpaceTime, (y.time : ℝ) < x.time →
      (evolvingMetricFlowOfSuperRicciFlowOn hJ
        (metricFamilySmoothOn_of_forall_locallySmooth hrf.locallySmooth)
        (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hJ hrf.locallySmooth)
        (hrf.isSuperRicciFlowOn.mono interior_subset)).regularPartHeatKernel x y =
        heatKernelOverOfLocallySmooth g hJ hrf.locallySmooth x.point x.time y.point y.time :=
  ⟨isRegularPartHeatKernelTwoVariable_regularPartHeatKernel hJ hJl, fun x y hyx =>
    regularPartHeatKernel_evolvingMetricFlowOfSuperRicciFlowOn hJ hJl hrf _ _ _ x y hyx⟩

end Bamler.SmoothFlow

end
