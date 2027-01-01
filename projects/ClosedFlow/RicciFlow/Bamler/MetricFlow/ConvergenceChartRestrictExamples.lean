/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRestrict
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicExamples

/-!
# Non-vacuity of chart restriction (lane item A0b)

Bamler, *Compactness theory of the space of super Ricci flows*, Section 9.4, the atlas form of
Theorem 9.21 (plan of scout S-L9). `RegularChart.restrictOpen` applied to a genuine regular chart:
the identity chart `sphereChart` of the shrinking round 2-sphere `g_t = |t| g₀` over `(-∞, 0)`,
restricted to the complement of a point of `S²` and to the times `(-2, -1)`. The examples check
the data (times, carrier, metric, slices) and the space-time map by `rfl`, nonempty chart times,
and the image formula `RegularChart.range_toSpaceTime_restrictOpen`.

What cannot be exercised before lane L7: `ConvergenceChart.restrict`,
`ConvergenceChart.exists_restrict` and the derived assertions of `ConvergenceChartDerived` take
an atlas member `K : ConvergenceChart P C J`, a chartwise form of Theorem 9.21 for a converging
sequence of metric flow pairs. The library has no such member yet; L7 (Lemma 9.23) is to produce
them. Their hypotheses are therefore exercised here only through the restricted regular chart,
which is the one new datum they add.
-/

open Set Filter Topology
open Bamler.SmoothFlow.ShrinkingRoundSphere

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence

/-- **A restricted regular chart of the shrinking round sphere**: the identity chart
`sphereChart` restricted to the open complement of a point `a ∈ S²` and to the relatively open
interval of times `(-2, -1) ⊆ (-∞, 0)` (`RegularChart.restrictOpen`). -/
abbrev sphereChartRestrict (a : S2) : sphereFlow.RegularChart :=
  RegularChart.restrictOpen sphereChart ⟨{a}ᶜ, isOpen_compl_singleton⟩ (Ioo (-2) (-1))
    (fun t ht => (lt_trans ht.2 (by norm_num) : t < 0)) ordConnected_Ioo
    fun _ ht => mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2)

/-- The restricted sphere chart has the chart times `(-2, -1)`, which are nonempty. -/
example (a : S2) : (sphereChartRestrict a).times = Ioo (-2) (-1) ∧
    ((sphereChartRestrict a).times).Nonempty :=
  ⟨rfl, ⟨-3 / 2, by norm_num, by norm_num⟩⟩

/-- The points of the restricted sphere chart manifold are the points of `S²` other than `a`. -/
example (a : S2) (p : (sphereChartRestrict a).Carrier) : p.1 ≠ a :=
  p.2

/-- The restricted sphere chart has the dimension of the sphere chart and the restricted
metrics `g_t|_{S² \ {a}}`. -/
example (a : S2) (t : ℝ) : (sphereChartRestrict a).dim = sphereChart.dim ∧
    (sphereChartRestrict a).metric t =
      (sphereChart.metric t).restrictOpen ⟨{a}ᶜ, isOpen_compl_singleton⟩ :=
  ⟨rfl, rfl⟩

/-- The slices and the space-time map of the restricted sphere chart are those of the sphere
chart (`RegularChart.toSpaceTime_restrictOpen`, by `rfl`). -/
example (a : S2) (p : (sphereChartRestrict a).Carrier) (t : (sphereChartRestrict a).times) :
    (sphereChartRestrict a).slice t p = sphereChart.slice ⟨t, lt_trans t.2.2 (by norm_num)⟩ p.1 ∧
    (sphereChartRestrict a).toSpaceTime (p, t) =
      sphereChart.toSpaceTime (p.1, ⟨t, lt_trans t.2.2 (by norm_num)⟩) :=
  ⟨rfl, rfl⟩

/-- The image of the restricted sphere chart in space-time is the image under the sphere chart of
`(S² \ {a}) × (-2, -1)` (`RegularChart.range_toSpaceTime_restrictOpen`). -/
example (a : S2) : range (sphereChartRestrict a).toSpaceTime =
    sphereChart.toSpaceTime '' {q | q.1 ≠ a ∧ (q.2 : ℝ) ∈ Ioo (-2) (-1)} :=
  RegularChart.range_toSpaceTime_restrictOpen _ _ _ _ _ _

end Bamler.MetricFlow.SmoothConvergence
