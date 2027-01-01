/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.TimeIndependenceHConcentrated
import RicciFlow.Bamler.MetricFlow.RegularPartSmoothFlow

/-!
# Non-vacuity of the time-independence step of Claim 9.12.1

Witnesses for `RicciFlow.Bamler.Spacetime.TimeIndependence` and
`RicciFlow.Bamler.Spacetime.TimeIndependenceHConcentrated`.

- `RicciFlow.Analysis.Heat.heatInitialRegularity_of_dim_eq_zero`: the per-flow analytic property
  `HeatInitialRegularity` holds for every family of metrics on a `0`-dimensional manifold, so it
  is satisfiable. (Its positive-dimensional instances are the content of the named, unproved,
  standard statement `LocalInitialRegularity`.)
- `Bamler.SmoothFlow.initialDataAttainment_evolvingMetricFlow`: the metric flow of a smooth
  Ricci flow on a compact manifold (journal Theorem 3.36; every point regular by IC-6) satisfies
  `InitialDataAttainment`, unconditionally (it is `H_n`-concentrated).
- `Bamler.SmoothFlow.transitionsTimeIndependent_evolvingMetricFlow` and
  `regularPartSpacetimeOfEvolvingMetricFlow`: for that flow, time independence and the Ricci flow
  spacetime structure on `R = 𝒳` follow from `LocalInitialRegularity` alone. The hypotheses of
  the conditional theorems are therefore met by an actual flow with `R = 𝒳`, apart from the
  named analytic statement.
-/

open Set Filter Topology Manifold
open DifferentialGeometry RicciFlow.Geometry RicciFlow.Analysis.Heat
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open Bamler.MetricFlow
open scoped Manifold ContDiff

noncomputable section

namespace RicciFlow.Analysis.Heat

/-- **`HeatInitialRegularity` is satisfiable**: it holds for every family of metrics on a
`0`-dimensional manifold (the chart space `ℝ⁰` is a point, so (C1) and (C2) are trivial). -/
theorem heatInitialRegularity_of_dim_eq_zero {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] [IsManifold (𝓡 0) ∞ M]
    (g : ℝ → SmoothRiemannianMetric (𝓡 0) M) (t₀ b : ℝ) : HeatInitialRegularity g t₀ b := by
  intro W _ _ _ z
  have := subsingleton_euclideanSpace_of_eq_zero (n := 0) rfl
  refine ⟨1, one_pos, 1, one_pos, 0, fun _ _ => 0, fun y _ => ?_, continuousOn_const,
    fun s _ y _ => hasFDerivAt_of_subsingleton _ _, fun s _ y _ y' _ => ?_⟩
  · rw [Subsingleton.elim y (extChartAt (𝓡 0) z z)]
    exact mem_extChartAt_target z
  · rw [Subsingleton.elim y y', sub_self, abs_zero, zero_mul]

end RicciFlow.Analysis.Heat

namespace Bamler.SmoothFlow

universe u

variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric (𝓡 n) M} {J : Set ℝ}

/-- The model `ℝⁿ`, `n ≥ 1`, has positive dimension. -/
private theorem neZero_finrank_euclideanSpace_ti :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

attribute [local instance] neZero_finrank_euclideanSpace_ti

/-- **`InitialDataAttainment` for the metric flow of a smooth Ricci flow**, unconditionally: the
metric flow of journal Theorem 3.36 over an interval `J` (heat kernel of the compact evolving
heat-kernel theorem) is `H_n`-concentrated. -/
theorem initialDataAttainment_evolvingMetricFlow (hJ : J.OrdConnected)
    (hrf : IsRicciFlowOn g J) :
    (evolvingMetricFlowOfSuperRicciFlowOn hJ
      (metricFamilySmoothOn_of_forall_locallySmooth hrf.locallySmooth)
      (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hJ hrf.locallySmooth)
      (hrf.isSuperRicciFlowOn.mono interior_subset)).InitialDataAttainment :=
  initialDataAttainment_of_isHConcentrated
    (isHConcentrated_evolvingMetricFlowOfSuperRicciFlowOn_of_locallySmooth hJ hrf.locallySmooth
      (hrf.isSuperRicciFlowOn.mono interior_subset))

/-- **Time independence of slice transitions for the metric flow of a smooth Ricci flow, modulo
the named analytic statement `LocalInitialRegularity`.** -/
theorem transitionsTimeIndependent_evolvingMetricFlow (hreg : LocalInitialRegularity.{u})
    (hJ : J.OrdConnected) (hrf : IsRicciFlowOn g J) :
    (evolvingMetricFlowOfSuperRicciFlowOn hJ
      (metricFamilySmoothOn_of_forall_locallySmooth hrf.locallySmooth)
      (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hJ hrf.locallySmooth)
      (hrf.isSuperRicciFlowOn.mono interior_subset)).TransitionsTimeIndependent :=
  transitionsTimeIndependent_of_localInitialRegularity hreg
    (initialDataAttainment_evolvingMetricFlow hJ hrf)

/-- **Journal Theorem 9.12(a) for the metric flow of a smooth Ricci flow, modulo
`LocalInitialRegularity`**: over a non-degenerate interval `J` without least element, the
regular part, which is all of space-time (IC-6,
`regularPart_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ_of_isRicciFlowOn`), is a Ricci flow
spacetime with the restricted regular charts as atlas. -/
def regularPartSpacetimeOfEvolvingMetricFlow (hreg : LocalInitialRegularity.{u})
    (hJ : J.OrdConnected) (hJn : J.Nontrivial) (hrf : IsRicciFlowOn g J) :
    RicciFlowSpacetime J (evolvingMetricFlowOfSuperRicciFlowOn hJ
      (metricFamilySmoothOn_of_forall_locallySmooth hrf.locallySmooth)
      (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hJ hrf.locallySmooth)
      (hrf.isSuperRicciFlowOn.mono interior_subset)).regularPart :=
  regularPartSpacetimeOfLocalInitialRegularity _ hJ hJn hreg
    (initialDataAttainment_evolvingMetricFlow hJ hrf)

/-- The regular part carrying the spacetime of `regularPartSpacetimeOfEvolvingMetricFlow` is all
of space-time when `J` has no least element (IC-6). -/
theorem regularPart_evolvingMetricFlow_eq_univ (hJ : J.OrdConnected)
    (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t) (hrf : IsRicciFlowOn g J) :
    (evolvingMetricFlowOfSuperRicciFlowOn hJ
      (metricFamilySmoothOn_of_forall_locallySmooth hrf.locallySmooth)
      (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hJ hrf.locallySmooth)
      (hrf.isSuperRicciFlowOn.mono interior_subset)).regularPart = univ :=
  regularPart_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ_of_isRicciFlowOn hJ hJl hrf

end Bamler.SmoothFlow

end
