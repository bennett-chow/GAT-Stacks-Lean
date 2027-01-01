/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelDef
import RicciFlow.Bamler.MetricFlow.RegularPartSmoothFlow

/-!
# Non-vacuity: the heat kernel of the metric flow of a smooth Ricci flow

For a smooth Ricci flow `(M, (g_t)_{t ∈ J})` on a compact connected boundaryless `n`-manifold,
`n ≥ 1`, over a left-open interval `J`, viewed as a metric flow by journal Theorem 3.36 with a
heat kernel `K` (`evolvingMetricFlowOfSuperRicciFlowOn`), every point is regular (`R = 𝒳`,
module `RegularPartSmoothFlow`). Here:

- `regularPartHeatKernel_evolvingMetricFlowOfSuperRicciFlowOn`: **the heat kernel on the regular
  part is the classical conjugate heat kernel**: `K_𝒳(x; y) = K(x, 𝔱(x); y, 𝔱(y))` for
  `𝔱(y) < 𝔱(x)`;
- `heatKernel_evolvingMetricFlowOfSuperRicciFlowOn_toFun`: the bundled heat kernel
  (journal Definition 9.14) of this metric flow, which exists by
  `isRegularPartHeatKernel_regularPartHeatKernel`, agrees with `K` on the domain;
- `heatKernel_evolvingMetricFlowOfSuperRicciFlowOn_of_isRicciFlowOn_pos`: the unconditional
  instance, with the heat kernel produced by the compact evolving heat-kernel theorem; there `K`
  is positive on the domain.

So all hypotheses of Theorem 9.12(f) as formalized (a left-open interval) are met by actual smooth
Ricci flows, and the abstract heat kernel is the expected one.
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
private theorem neZero_finrank_euclideanSpace' :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

attribute [local instance] neZero_finrank_euclideanSpace' borelOf

section Chart

variable (hJ : J.OrdConnected) (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t) (hrf : IsRicciFlowOn g J)
  (hg : ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d, MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g)
  (hK : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsEvolvingHeatKernel g c d K)
  (hsrf : IsSuperRicciFlowOn g (interior J))

/-- The evolving metric flow over `J`, in this file. -/
local notation "𝓕" => evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf

include hJl hrf in
/-- **The heat kernel on the regular part of the metric flow of a smooth Ricci flow is the
classical conjugate heat kernel**: `K_𝒳(x; y) = K(x, 𝔱(x); y, 𝔱(y))` whenever `𝔱(y) < 𝔱(x)`. -/
theorem regularPartHeatKernel_evolvingMetricFlowOfSuperRicciFlowOn (x y : (𝓕).SpaceTime)
    (hyx : (y.time : ℝ) < x.time) :
    (𝓕).regularPartHeatKernel x y = K x.point x.time y.point y.time := by
  set φ := evolvingRegularChart hJ hJl hrf hg hK hsrf with hφdef
  have hs : (y.time : ℝ) ∈ φ.openTimes := ⟨y.time.2, self_mem_nhdsWithin⟩
  have hKxy := hK y.time y.time.2 x.time x.time.2 hyx.le
  have hcont : Continuous fun p : M => K x.point x.time p y.time :=
    (continuous_of_kernelSmoothOn hKxy.smooth le_rfl hyx le_rfl).comp
      (continuous_const.prodMk continuous_id)
  have hpos : ∀ p : M, 0 ≤ K x.point x.time p y.time := fun p =>
    (hKxy.positive _ _ le_rfl hyx le_rfl x.point p).le
  have hdens : Measure.comap (φ.slice ⟨y.time, hs.1⟩)
      ((𝓕).kernel ⟨y.time, φ.times_subset hs.1⟩ x.time hyx.le x.point) =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric y.time)).withDensity
        fun p => ENNReal.ofReal (K x.point x.time p y.time) := by
    have : SigmaFinite (riemannianVolumeMeasure (𝓡 n) M (g y.time)) :=
      riemannianVolumeMeasure_sigmaFinite (g y.time)
    refine (Measure.comap_id _).trans (Measure.ext fun A _ => ?_)
    refine (evolvingMetricFlowOfSuperRicciFlowOn_kernel_apply hJ hg hK hsrf
      (s := y.time) (t := x.time) hyx x.point A).trans ?_
    exact (withDensity_apply' (μ := riemannianVolumeMeasure (𝓡 n) M (g y.time)) _ A).symm
  have h := eq_regularPartHeatKernel_of_comap_eq_withDensity hJ hJl φ x hs hyx hcont hpos hdens
    y.point
  exact h.symm

include hJl hrf in
/-- **The bundled heat kernel of the metric flow of a smooth Ricci flow** (journal
Definition 9.14, existence by Theorem 9.12(f)) is the classical conjugate heat kernel on the
domain. -/
theorem heatKernel_evolvingMetricFlowOfSuperRicciFlowOn_toFun (x y : (𝓕).SpaceTime)
    (hyx : (y.time : ℝ) < x.time) :
    (heatKernel (F := 𝓕) hJ hJl).toFun x y = K x.point x.time y.point y.time :=
  regularPartHeatKernel_evolvingMetricFlowOfSuperRicciFlowOn hJ hJl hrf hg hK hsrf x y hyx

end Chart

/-- **Unconditional non-vacuity of Theorem 9.12(f).** For a smooth Ricci flow over an interval
`J` without least element on a compact connected boundaryless `n`-manifold, `n ≥ 1`, the metric
flow built from the compact evolving heat kernel has a heat kernel (journal Definition 9.14) whose
values on the domain `{(x;y) : 𝔱(y) < 𝔱(x)}` (all `y` are regular) are those of the classical
kernel, hence positive. -/
theorem heatKernel_evolvingMetricFlowOfSuperRicciFlowOn_of_isRicciFlowOn_pos
    (hJ : J.OrdConnected) (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t) (hrf : IsRicciFlowOn g J)
    (x y : (evolvingMetricFlowOfSuperRicciFlowOn hJ
      (metricFamilySmoothOn_of_forall_locallySmooth hrf.locallySmooth)
      (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hJ hrf.locallySmooth)
      (hrf.isSuperRicciFlowOn.mono interior_subset)).SpaceTime)
    (hyx : (y.time : ℝ) < x.time) :
    y ∈ (evolvingMetricFlowOfSuperRicciFlowOn hJ
      (metricFamilySmoothOn_of_forall_locallySmooth hrf.locallySmooth)
      (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hJ hrf.locallySmooth)
      (hrf.isSuperRicciFlowOn.mono interior_subset)).regularPart ∧
    0 < (heatKernel hJ hJl).toFun x y := by
  refine ⟨isRegularPoint_evolvingMetricFlowOfSuperRicciFlowOn hJ hJl hrf _ _ _ y, ?_⟩
  rw [heatKernel_evolvingMetricFlowOfSuperRicciFlowOn_toFun hJ hJl hrf _ _ _ x y hyx]
  exact (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hJ hrf.locallySmooth
    y.time y.time.2 x.time x.time.2 hyx.le).positive _ _ le_rfl hyx le_rfl _ _

end Bamler.SmoothFlow

end
