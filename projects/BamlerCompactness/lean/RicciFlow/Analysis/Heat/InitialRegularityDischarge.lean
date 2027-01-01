/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.InitialRegularity
import RicciFlow.Analysis.Heat.InitialRegularityLocal

/-!
# The named analytic statement `LocalInitialRegularity` is a theorem

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, proof of
journal Theorem 9.12, Claim 9.12.1: "by local parabolic regularity theory (see also
Lemma 9.15), `u_1, u_2` are smooth solutions to the heat equation on their entire domains".

`RicciFlow.Analysis.Heat.LocalInitialRegularity` (module `InitialRegularity`) names this input:
for every Hausdorff `n`-manifold `M` and every family of metrics `g` that is smooth up to the
ends of `[t₀, b]`, `t₀ < b`, the heat equation of `g` has local regularity up to `t₀`
(`HeatInitialRegularity g t₀ b`). The theorems of Claim 9.12.1 (IC-18, modules
`TimeIndependence`, `TimeIndependenceHConcentrated`, `TimeIndependenceExamples`) and of
Proposition 9.17(c) (IC-25, module `RegularPartIntrinsicBall`) take it as the explicit
hypothesis `hreg : LocalInitialRegularity`.

This file proves the statement, so every such `hreg` can be supplied by `localInitialRegularity`.
The proof is IC-29's `heatInitialRegularity_of_metricFamilyLocallySmoothOn` (module
`InitialRegularityLocal`), which covers every Hausdorff manifold; `LocalInitialRegularity`
quantifies only over Hausdorff manifolds.

The module `InitialRegularity` cannot import the proof, since `InitialRegularityLocal` imports
`InitialRegularity`; this file imports both. The conditional theorems keep their statements.

## Main results

- `localInitialRegularity`: `LocalInitialRegularity`, in every universe.
-/

namespace RicciFlow.Analysis.Heat

universe u

/-- **Local parabolic regularity up to the initial time holds.** The named analytic statement
`LocalInitialRegularity` is true: on every Hausdorff `n`-manifold, every family of metrics that is
smooth up to the ends of `[t₀, b]`, `t₀ < b`, satisfies `HeatInitialRegularity g t₀ b`
(`heatInitialRegularity_of_metricFamilyLocallySmoothOn`). It discharges the hypothesis `hreg` of
the time-independence theorems of Claim 9.12.1 and of Proposition 9.17(c). -/
theorem localInitialRegularity : LocalInitialRegularity.{u} := by
  intro _ _ _ _ _ _ _ _ _ htb hg
  exact heatInitialRegularity_of_metricFamilyLocallySmoothOn htb hg

end RicciFlow.Analysis.Heat
