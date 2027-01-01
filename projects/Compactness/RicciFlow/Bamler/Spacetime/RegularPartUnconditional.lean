/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.InitialRegularityDischarge
import RicciFlow.Bamler.Spacetime.TimeIndependenceExamples
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicBall
import RicciFlow.Bamler.MetricFlow.RegularPartSecondCountable

/-!
# Claim 9.12.1, Theorem 9.12(a) and Proposition 9.17(c), unconditionally

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, journal
Theorem 9.12(a) with Claim 9.12.1, and Proposition 9.17(c) (`Prop_RR_intrinsic`,
arXiv 2008.09298v2).

The time-independence theorems of Claim 9.12.1 (IC-18, modules `TimeIndependence`,
`TimeIndependenceHConcentrated`, `TimeIndependenceExamples`) and Proposition 9.17(c) (IC-25,
module `RegularPartIntrinsicBall`) were proved modulo the named analytic statement
`RicciFlow.Analysis.Heat.LocalInitialRegularity`, an explicit hypothesis `hreg`. That hypothesis
is now discharged: `RicciFlow.Analysis.Heat.localInitialRegularity` (module
`InitialRegularityDischarge`, from IC-29's `heatInitialRegularity_of_metricFamilyLocallySmoothOn`)
proves it. This file states the resulting theorems with the paper's hypotheses, plus
`H`-concentration for Claim 9.12.1 and Theorem 9.12(a) (see "Hypotheses" below). The conditional
theorems are unchanged; each result here is its conditional version applied to
`localInitialRegularity`.

## Main results

- `Bamler.MetricFlow.IsHConcentrated.transitionsTimeIndependent`: **Claim 9.12.1** (time
  independence of slice transitions) for every `H`-concentrated metric flow over any set of times.
- `Bamler.MetricFlow.InitialDataAttainment.transitionsTimeIndependent`: the same for every metric
  flow attaining its initial data in the sense of `InitialDataAttainment` (Bamler's proof asserts
  this attainment; it is proved here for `H`-concentrated flows).
- `Bamler.MetricFlow.IsHConcentrated.regularPartSpacetime`: **journal Theorem 9.12(a)**, the Ricci
  flow spacetime structure on the regular part `R` of an `H`-concentrated metric flow over a
  non-degenerate interval, with the restricted regular charts as atlas
  (`IsHConcentrated.regularPartSpacetime_atlas`).
- `Bamler.MetricFlow.IsHConcentrated.regularPartSpacetime_spec`: **journal Theorem 9.12(a) in
  full**: that spacetime has the time function of the flow and the restricted regular charts as
  atlas, and `R` is second countable (IC-15, `secondCountableTopology_regularPart_of_ordConnected`,
  which needs neither `H`-concentration nor time independence).
- `Bamler.MetricFlow.InitialDataAttainment.regularPartSpacetime`: the spacetime structure of
  Theorem 9.12(a) for every metric flow over a non-degenerate interval that attains its initial
  data, with the restricted regular charts as atlas
  (`InitialDataAttainment.regularPartSpacetime_atlas`).
- `Bamler.MetricFlow.regularBallsAgree_of_isHConcentrated`: **journal Proposition 9.17(c)** for
  every `H`-concentrated, almost always intrinsic metric flow over a left-open interval.
- `RicciFlow.Geometry.IsRicciFlowOn.transitionsTimeIndependent_evolvingMetricFlow` and
  `RicciFlow.Geometry.IsRicciFlowOn.regularPartSpacetimeOfEvolvingMetricFlow`: the smooth-flow
  instances of `TimeIndependenceExamples` (the metric flow of a smooth Ricci flow on a compact
  connected manifold, journal Theorem 3.36) without `hreg`.

## Hypotheses

Claim 9.12.1 and Theorem 9.12 in the paper assume no `H`-concentration: there, the attainment of
initial data (`InitialDataAttainment`) is asserted from Proposition 3.40(f), which covers only
left-open intervals and says nothing at the initial time (R-TI, Finding 1). Whether the
attainment follows from Definition 9.11 (2)–(5) is open, so for general metric flows Claim 9.12.1
and Theorem 9.12(a) are stated modulo it (`InitialDataAttainment.transitionsTimeIndependent`,
`InitialDataAttainment.regularPartSpacetime`). The `H`-concentrated statements here use
`H`-concentration only to prove that attainment (`initialDataAttainment_of_isHConcentrated`);
Bamler's later applications are to `H`-concentrated flows. Proposition 9.17(c) assumes
`H`-concentration in the paper.
-/

open Set Filter Topology Manifold
open DifferentialGeometry RicciFlow.Geometry RicciFlow.Analysis.Heat
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff NNReal

noncomputable section

universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- **Claim 9.12.1 for metric flows that attain their initial data.** A metric flow (over any set
of times) satisfying `InitialDataAttainment` has time-independent slice transitions. This is
`transitionsTimeIndependent_of_localInitialRegularity` with its hypothesis
`LocalInitialRegularity` discharged by `localInitialRegularity`. -/
theorem InitialDataAttainment.transitionsTimeIndependent (hatt : F.InitialDataAttainment) :
    F.TransitionsTimeIndependent :=
  transitionsTimeIndependent_of_localInitialRegularity localInitialRegularity hatt

/-- **Claim 9.12.1 for `H`-concentrated metric flows.** Every `H`-concentrated metric flow (over
any set of times) has time-independent slice transitions: for regular charts `φ, ψ`, if
`φ(y, t) = ψ(z, t)` then `φ(·, s)` and `ψ(·, s)` correspond under one fixed slice transition for
all `s` near `t`. This is `transitionsTimeIndependent_of_isHConcentrated` with its hypothesis
`LocalInitialRegularity` discharged by `localInitialRegularity`. -/
theorem IsHConcentrated.transitionsTimeIndependent {H : ℝ≥0} (hF : F.IsHConcentrated H) :
    F.TransitionsTimeIndependent :=
  transitionsTimeIndependent_of_isHConcentrated localInitialRegularity hF

/-- **Journal Theorem 9.12(a) for `H`-concentrated metric flows (spacetime structure).** The
regular part `R` of an `H`-concentrated metric flow over a non-degenerate interval, with the
restricted regular charts as atlas (`IsHConcentrated.regularPartSpacetime_atlas`), is a Ricci flow
spacetime. This is `regularPartSpacetimeOfIsHConcentrated F hI hIn localInitialRegularity hF`;
the hypotheses `hI` and `hIn` are those of the conditional version.

Second countability of `R`, the remaining assertion of Theorem 9.12(a), is not part of
`RicciFlowSpacetime`; it holds under the same `hI` and `hIn`
(`secondCountableTopology_regularPart_of_ordConnected`); `IsHConcentrated.regularPartSpacetime_spec`
states the time function, the atlas and second countability together. -/
def IsHConcentrated.regularPartSpacetime {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) : RicciFlowSpacetime I F.regularPart :=
  F.regularPartSpacetimeOfIsHConcentrated hI hIn localInitialRegularity hF

/-- The atlas of `IsHConcentrated.regularPartSpacetime`: the restricted regular charts. -/
theorem IsHConcentrated.regularPartSpacetime_atlas {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) :
    (hF.regularPartSpacetime hI hIn).atlas = range RegularChart.toRegularPartChart :=
  rfl

/-- **Journal Theorem 9.12(a) for `H`-concentrated metric flows, all assertions.** For an
`H`-concentrated metric flow over a non-degenerate interval, the Ricci flow spacetime
`IsHConcentrated.regularPartSpacetime` on the regular part `R` has the time function of the flow
and the restricted regular charts as atlas, and `R` is second countable (IC-15's
`secondCountableTopology_regularPart_of_ordConnected`, which needs neither `H`-concentration nor
time independence). -/
theorem IsHConcentrated.regularPartSpacetime_spec {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) :
    (∀ x, (hF.regularPartSpacetime hI hIn).time x = ((x : F.SpaceTime).time : ℝ)) ∧
      (hF.regularPartSpacetime hI hIn).atlas = range RegularChart.toRegularPartChart ∧
      SecondCountableTopology F.regularPart :=
  ⟨fun _ => rfl, rfl, secondCountableTopology_regularPart_of_ordConnected hI hIn⟩

/-- **Journal Theorem 9.12(a) for metric flows that attain their initial data (spacetime
structure).** The regular part `R` of a metric flow over a non-degenerate interval satisfying
`InitialDataAttainment`, with the restricted regular charts as atlas
(`InitialDataAttainment.regularPartSpacetime_atlas`), is a Ricci flow spacetime. This is
`regularPartSpacetimeOfTransitionsTimeIndependent` applied to
`InitialDataAttainment.transitionsTimeIndependent` (equivalently,
`regularPartSpacetimeOfLocalInitialRegularity` with `LocalInitialRegularity` discharged by
`localInitialRegularity`). Second countability of `R` holds under the same `hI` and `hIn`
(`secondCountableTopology_regularPart_of_ordConnected`). -/
def InitialDataAttainment.regularPartSpacetime (hatt : F.InitialDataAttainment)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) : RicciFlowSpacetime I F.regularPart :=
  F.regularPartSpacetimeOfTransitionsTimeIndependent hI hIn hatt.transitionsTimeIndependent

/-- The atlas of `InitialDataAttainment.regularPartSpacetime`: the restricted regular charts. -/
theorem InitialDataAttainment.regularPartSpacetime_atlas (hatt : F.InitialDataAttainment)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) :
    (hatt.regularPartSpacetime hI hIn).atlas = range RegularChart.toRegularPartChart :=
  rfl

/-- **Journal Proposition 9.17(c).** Every `H`-concentrated, almost always intrinsic metric flow
over a left-open interval satisfies `RegularBallsAgree`: if the ball `B_{g_t}(x, r)` of `R_t` is
relatively compact in `R_t`, then `B_{g_t}(x, r) = B(x, r)` and `d_{g_t} = d_t` on it. This is
`regularBallsAgree_of_localInitialRegularity` with its hypothesis `LocalInitialRegularity`
discharged by `localInitialRegularity`. -/
theorem regularBallsAgree_of_isHConcentrated {H : ℝ≥0} (hH : F.IsHConcentrated H)
    (hai : F.IsAlmostAlwaysIntrinsic) (hI : I.OrdConnected) (hIl : ∀ s ∈ I, ∃ r ∈ I, r < s) :
    F.RegularBallsAgree :=
  regularBallsAgree_of_localInitialRegularity localInitialRegularity hH hai hI hIl

end Bamler.MetricFlow

namespace Bamler.SmoothFlow

open Bamler.MetricFlow

variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric (𝓡 n) M} {J : Set ℝ}

/-- The model `ℝⁿ`, `n ≥ 1`, has positive dimension. -/
private theorem neZero_finrank_euclideanSpace_unconditional :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

attribute [local instance] neZero_finrank_euclideanSpace_unconditional

/-- **Time independence of slice transitions for the metric flow of a smooth Ricci flow.** For a
smooth Ricci flow on a compact connected manifold over an interval `J`, the metric flow of journal
Theorem 3.36 has time-independent slice transitions. This is
`transitionsTimeIndependent_evolvingMetricFlow` without its hypothesis `LocalInitialRegularity`. -/
theorem _root_.RicciFlow.Geometry.IsRicciFlowOn.transitionsTimeIndependent_evolvingMetricFlow
    (hrf : IsRicciFlowOn g J) (hJ : J.OrdConnected) :
    (evolvingMetricFlowOfSuperRicciFlowOn hJ
      (metricFamilySmoothOn_of_forall_locallySmooth hrf.locallySmooth)
      (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hJ hrf.locallySmooth)
      (hrf.isSuperRicciFlowOn.mono interior_subset)).TransitionsTimeIndependent :=
  Bamler.SmoothFlow.transitionsTimeIndependent_evolvingMetricFlow localInitialRegularity hJ hrf

/-- **Journal Theorem 9.12(a) for the metric flow of a smooth Ricci flow (spacetime structure).**
Over a non-degenerate interval `J`, the regular part of the metric flow of a smooth Ricci flow on
a compact connected manifold (all of space-time when `J` has no least element,
`regularPart_evolvingMetricFlow_eq_univ`) is a Ricci flow spacetime with the restricted regular
charts as atlas. This is `regularPartSpacetimeOfEvolvingMetricFlow` without its hypothesis
`LocalInitialRegularity`. -/
def _root_.RicciFlow.Geometry.IsRicciFlowOn.regularPartSpacetimeOfEvolvingMetricFlow
    (hrf : IsRicciFlowOn g J) (hJ : J.OrdConnected) (hJn : J.Nontrivial) :
    RicciFlowSpacetime J (evolvingMetricFlowOfSuperRicciFlowOn hJ
      (metricFamilySmoothOn_of_forall_locallySmooth hrf.locallySmooth)
      (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hJ hrf.locallySmooth)
      (hrf.isSuperRicciFlowOn.mono interior_subset)).regularPart :=
  Bamler.SmoothFlow.regularPartSpacetimeOfEvolvingMetricFlow localInitialRegularity hJ hJn hrf

end Bamler.SmoothFlow

end
