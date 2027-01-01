/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelPositive
import RicciFlow.Bamler.MetricFlow.RegularPartSmoothFlow

/-!
# Non-vacuity: positivity of the heat kernel of the metric flow of a smooth Ricci flow

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 9.12(f)
(`synthflow31-arxiv-2.tex` l.4982–4988) and Definition 9.14 (l.5000–5002). Lane F-912f, step 2.

Let `(M, (g_t)_{t ∈ J})` be a smooth Ricci flow on a compact connected boundaryless `n`-manifold,
`n ≥ 1`, over a left-open interval `J`, with a heat kernel `K`. Its metric flow
(`evolvingMetricFlowOfSuperRicciFlowOn`, journal Theorem 3.36) is `H_n`-concentrated
(`isHConcentrated_evolvingMetricFlowOfSuperRicciFlowOn_bamlerHn`) and every point is regular
(`isRegularPoint_evolvingMetricFlowOfSuperRicciFlowOn`). So the hypotheses of the headline
`regularPartHeatKernel_pos_of_isHConcentrated` are met by actual flows:

- `regularPartHeatKernel_evolvingMetricFlowOfSuperRicciFlowOn_pos`: `K_𝒳(x;y) > 0` whenever
  `𝔱(y) < 𝔱(x)`;
- `heatKernel_evolvingMetricFlowOfSuperRicciFlowOn_pos`: the same for the bundled heat kernel;
- `mem_sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn`: every point lies in the intrinsic
  support of its slice, the condition in `regularPartHeatKernel_pos_iff_mem_sliceSupport`.

This agrees with `heatKernel_evolvingMetricFlowOfSuperRicciFlowOn_of_isRicciFlowOn_pos`, where
positivity comes from the classical kernel.

## Labels

- P: all three results (examples of the C headline, with its hypotheses discharged).
-/

open Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open Bamler.MetricFlow
open scoped Manifold ContDiff

noncomputable section

namespace Bamler.SmoothFlow

universe u

variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric (𝓡 n) M} {K : KernelFunction M} {J : Set ℝ}

/-- The model `ℝⁿ`, `n ≥ 1`, has positive dimension. -/
private theorem neZero_finrank_euclideanSpace_of_pos :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

attribute [local instance] neZero_finrank_euclideanSpace_of_pos

variable (hJ : J.OrdConnected) (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t) (hrf : IsRicciFlowOn g J)
  (hg : ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d, MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g)
  (hK : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsEvolvingHeatKernel g c d K)
  (hsrf : IsSuperRicciFlowOn g (interior J))

/-- The evolving metric flow over `J`, in this file. -/
local notation "𝓕" => evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf

include hJl hrf in
/-- **Theorem 9.12(f) with `ℝ₊ = (0, ∞)` for a smooth Ricci flow**, from the `H`-concentration
headline: `K_𝒳(x;y) > 0` whenever `𝔱(y) < 𝔱(x)`. -/
theorem regularPartHeatKernel_evolvingMetricFlowOfSuperRicciFlowOn_pos (x y : (𝓕).SpaceTime)
    (hyx : (y.time : ℝ) < x.time) : 0 < (𝓕).regularPartHeatKernel x y :=
  regularPartHeatKernel_pos_of_isHConcentrated hJ hJl
    (isHConcentrated_evolvingMetricFlowOfSuperRicciFlowOn_bamlerHn hJ hg hK hsrf)
    (isRegularPoint_evolvingMetricFlowOfSuperRicciFlowOn hJ hJl hrf hg hK hsrf y) hyx

include hJl hrf in
/-- **The bundled heat kernel of a smooth Ricci flow is positive** (journal Definition 9.14), from
`RegularPartHeatKernel.pos_of_isHConcentrated`. -/
theorem heatKernel_evolvingMetricFlowOfSuperRicciFlowOn_pos (x y : (𝓕).SpaceTime)
    (hyx : (y.time : ℝ) < x.time) : 0 < (heatKernel (F := 𝓕) hJ hJl).toFun x y :=
  RegularPartHeatKernel.pos_of_isHConcentrated hJ hJl
    (isHConcentrated_evolvingMetricFlowOfSuperRicciFlowOn_bamlerHn hJ hg hK hsrf) _
    (isRegularPoint_evolvingMetricFlowOfSuperRicciFlowOn hJ hJl hrf hg hK hsrf y) hyx

include hJl hrf in
/-- **Every point of the metric flow of a smooth Ricci flow lies in the intrinsic support of its
slice**, from `mem_sliceSupport_of_initialDataAttainment` and the `H`-concentration. -/
theorem mem_sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn (y : (𝓕).SpaceTime) :
    y.point ∈ (𝓕).sliceSupport y.time :=
  mem_sliceSupport_of_initialDataAttainment hJ hJl (initialDataAttainment_of_isHConcentrated
    (isHConcentrated_evolvingMetricFlowOfSuperRicciFlowOn_bamlerHn hJ hg hK hsrf))
    (isRegularPoint_evolvingMetricFlowOfSuperRicciFlowOn hJ hJl hrf hg hK hsrf y)

end Bamler.SmoothFlow

end
