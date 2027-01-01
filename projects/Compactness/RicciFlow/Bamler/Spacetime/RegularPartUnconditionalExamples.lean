/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.RegularPartUnconditional
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicBallExamples

/-!
# Claim 9.12.1, Theorem 9.12(a) and Proposition 9.17(c) on the shrinking round sphere

Non-vacuity witnesses for `RicciFlow.Bamler.Spacetime.RegularPartUnconditional`: the
unconditional theorems apply to the metric flow of the shrinking round 2-sphere
`g_t = |t| g₀` over `(-∞, 0)` (`sphereFlow`, journal Theorem 3.36, `H₂`-concentrated, intrinsic,
every point regular), with no `LocalInitialRegularity` hypothesis.

- `transitionsTimeIndependent_sphereFlow`: time independence of slice transitions (Claim 9.12.1).
- `regularPartSpacetime_spec_sphereFlow`: journal Theorem 9.12(a).
- `regularBallsAgree_sphereFlow_of_isHConcentrated`: journal Proposition 9.17(c) from the
  `H`-concentrated theorem. On a smooth flow `d_{g_t} = d_t` holds anyway
  (`regularBallsAgree_sphereFlow`); the instance shows that the hypotheses hold together.
- The smooth-flow corollaries and `InitialDataAttainment.transitionsTimeIndependent` apply to the
  same flow, and worldline points of the identity chart agree at one time iff they agree at an
  earlier one (`WorldlineLink.eq_iff`), now without any unproved hypothesis.
-/

open Set Filter Topology Manifold
open DifferentialGeometry RicciFlow.Geometry RicciFlow.Analysis.Heat Bamler.MetricFlow
open scoped Manifold ContDiff NNReal

noncomputable section

namespace Bamler.SmoothFlow.ShrinkingRoundSphere

/-- The negative half-line has two distinct points. -/
theorem nontrivial_Iio_zero : (Iio (0 : ℝ)).Nontrivial :=
  ⟨-2, by norm_num, -1, by norm_num, by norm_num⟩

/-- **Claim 9.12.1 on the shrinking round sphere, unconditionally**: the slice transitions of
`sphereFlow` do not depend on time. -/
theorem transitionsTimeIndependent_sphereFlow : sphereFlow.TransitionsTimeIndependent :=
  isHConcentrated_sphereFlow.transitionsTimeIndependent

/-- **Journal Theorem 9.12(a) on the shrinking round sphere, unconditionally**: the regular part
(all of space-time) of `sphereFlow` is a Ricci flow spacetime with the time function of the flow
and the restricted regular charts as atlas, and it is second countable. -/
theorem regularPartSpacetime_spec_sphereFlow :
    (∀ x, (isHConcentrated_sphereFlow.regularPartSpacetime ordConnected_Iio
        nontrivial_Iio_zero).time x = ((x : sphereFlow.SpaceTime).time : ℝ)) ∧
      (isHConcentrated_sphereFlow.regularPartSpacetime ordConnected_Iio nontrivial_Iio_zero).atlas =
        range RegularChart.toRegularPartChart ∧
      SecondCountableTopology sphereFlow.regularPart :=
  isHConcentrated_sphereFlow.regularPartSpacetime_spec ordConnected_Iio nontrivial_Iio_zero

/-- **Journal Proposition 9.17(c) on the shrinking round sphere, from the unconditional
`H`-concentrated theorem**: all hypotheses of `regularBallsAgree_of_isHConcentrated` hold. -/
theorem regularBallsAgree_sphereFlow_of_isHConcentrated : sphereFlow.RegularBallsAgree :=
  regularBallsAgree_of_isHConcentrated isHConcentrated_sphereFlow
    isAlmostAlwaysIntrinsic_sphereFlow ordConnected_Iio forall_exists_lt_Iio

/-- **The smooth-flow corollary applies**: time independence for the metric flow of the shrinking
sphere's Ricci flow, from `IsRicciFlowOn` alone. -/
example : sphereFlow.TransitionsTimeIndependent :=
  isRicciFlowOn_flow.transitionsTimeIndependent_evolvingMetricFlow ordConnected_Iio

/-- **The smooth-flow spacetime applies**: the regular part of `sphereFlow` is a Ricci flow
spacetime, from `IsRicciFlowOn` alone. -/
example : RicciFlowSpacetime (Iio (0 : ℝ)) sphereFlow.regularPart :=
  isRicciFlowOn_flow.regularPartSpacetimeOfEvolvingMetricFlow ordConnected_Iio nontrivial_Iio_zero

/-- **The attainment form applies**: `sphereFlow` attains its initial data, hence has
time-independent slice transitions. -/
example : sphereFlow.TransitionsTimeIndependent :=
  InitialDataAttainment.transitionsTimeIndependent
    (initialDataAttainment_evolvingMetricFlow ordConnected_Iio isRicciFlowOn_flow)

/-- **`WorldlineLink.eq_iff` on the shrinking round sphere, unconditionally**: worldline points of
the identity chart agree at time `t` if and only if they agree at time `s ≤ t`. -/
example (s t : Iio (0 : ℝ)) (hst : s ≤ t) (p q : S2) :
    sphereChart.slice ⟨t, t.2⟩ p = sphereChart.slice ⟨t, t.2⟩ q ↔
      sphereChart.slice ⟨s, s.2⟩ p = sphereChart.slice ⟨s, s.2⟩ q :=
  WorldlineLink.eq_iff transitionsTimeIndependent_sphereFlow hst
    (sphereChart.worldlineLink (Icc_subset_openTimes_sphereChart s t) s.2 t.2 p)
    (sphereChart.worldlineLink (Icc_subset_openTimes_sphereChart s t) s.2 t.2 q)

end Bamler.SmoothFlow.ShrinkingRoundSphere

end
