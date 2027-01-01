/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.RegularPartUniqueSpacetime
import RicciFlow.Bamler.Spacetime.RegularPartUniqueExamples
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRestrictExamples
import RicciFlow.Bamler.MetricFlow.RegularChartMeasureExamples

/-!
# Theorem 9.12's uniqueness sentence: non-vacuity, consumers and the contract

Examples for `RegularPartUniqueSpacetime`: Bamler, *Compactness theory of the space of super
Ricci flows*, Inventiones 2023, journal Theorem 9.12, closing sentence (TeX
`synthflow31-arxiv-2.tex` l.4989), (b) (l.4975–4976) and (c) (l.4977–4978). Lane U2, checkpoint
**U2-D**.

- **The library's structure** satisfies (c) chart-wise for every `hcompat`
  (`heat_regularPartSlice_regularPartSpacetime`), and the `H`-concentrated headline applies to it
  with every hypothesis supplied (`u2LibraryHeadline`).
- **R-U1's C3, dimension 0** (`u2OnePointHeadline`): the one-chart structure on `R` of the
  one-point flow over `ℝ`, with its `hb` and `hc`, in the `InitialDataAttainment` form. The proof
  runs through U2-B's dimension-0 branch.
- **R-U1's C2, shrinking sphere** (`u2SphereRestrictHeadline`): a one-chart competing structure
  on `R` of `sphereFlow`, not the library's atlas, with its `hb` and `hc`, against the restricted
  chart `sphereChartRestrict a` (carrier `S² \ {a}`, times `(-2, -1)`). Both directions, between
  different carrier types.
- **Contract check.** The two headlines and the union corollary are restated from S-912U's probe
  (`S912UProbe.lean` l.48–65, l.69–86, l.91–109) after the rename map only (`chartSlice κ htime`
  to `κ.regularPartSlice htime`, `retime` to `SpacetimeChart.retime`, and the first name to
  `InitialDataAttainment.compatible_of_chartwise`; one line rebroken at 100 characters), and
  proved by the library theorems. A silent `run_cmd` compares the elaborated types with `==` and
  with `Expr.equal` (binder names and annotations), and the universe parameters, and throws on
  any difference. Negative control: the two headlines have different types.

Labels: **P** (examples and non-vacuity); no new `def`.
-/

open Set Filter Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature RicciFlow.Geometry
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- **The library's structure satisfies (c) chart-wise** (journal Theorem 9.12(c), TeX
l.4977–4978, in the form of Definition 9.11 (4), l.4958; S-912U's `hc_library`, for every
`hcompat`): the headlines' `hc`, from field (4) of each regular chart. -/
theorem heat_regularPartSlice_regularPartSpacetime (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart) :
    ∀ κ ∈ (F.regularPartSpacetime hI hIn hcompat).atlas, ∀ (J : Set ℝ) (hJ : J ⊆ κ.times),
      J.OrdConnected → (∀ t ∈ J, ∃ s ∈ J, s < t) →
      ∀ u : (F.restrict (hJ.trans κ.times_subset)).HeatFlow,
        (∃ C : ℝ, ∀ t y, |u.value t y| ≤ C) →
      ∀ v : ℝ → κ.Carrier → ℝ,
        (∀ (t : ℝ) (ht : t ∈ J) (y : κ.Carrier),
          v t y = u.value ⟨t, ht⟩ (κ.regularPartSlice (fun _ => rfl) ⟨t, hJ ht⟩ y)) →
        ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
          IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily κ.metric) v := by
  rintro _ ⟨φ, rfl⟩ J hJ hJc hJl u hu v hv c hc d hd hcd
  exact φ.heat J (hJ.trans φ.openTimes_subset) hJc hJl u hu v hv c hc d hd hcd

/-- **Non-vacuity: the `H`-concentrated headline on the library's own structure** (journal
Theorem 9.12, closing sentence, TeX l.4989), with every hypothesis supplied: `hb` from U1's
`localIsometry_regularPartSlice_regularPartSpacetime` and `hc` from
`heat_regularPartSlice_regularPartSpacetime`. -/
theorem u2LibraryHeadline {H : ℝ≥0} (hF : F.IsHConcentrated H) (hI : I.OrdConnected)
    (hIn : I.Nontrivial) :
    ∀ κ ∈ (hF.regularPartSpacetime hI hIn).atlas,
      ∀ φ ∈ (hF.regularPartSpacetime hI hIn).atlas,
        (SpacetimeChart.retime κ fun _ => rfl).Compatible φ ∧
          φ.Compatible (SpacetimeChart.retime κ fun _ => rfl) :=
  IsHConcentrated.compatible_of_chartwise hF hI hIn _ (fun _ => rfl)
    (localIsometry_regularPartSlice_regularPartSpacetime hI hIn
      (RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
        hF.transitionsTimeIndependent))
    (heat_regularPartSlice_regularPartSpacetime hI hIn
      (RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
        hF.transitionsTimeIndependent))

/-- **R-U1's C3: the closing sentence in dimension `0`.** The one-chart structure on `R` of the
one-point flow over `ℝ` satisfies `hb` and `hc` (fields (3) and (4) of `onePointChart`), and the
`InitialDataAttainment` headline makes its chart, retimed, and the library's chart compatible
both ways. Every transition has dimension `0` (U2-B's discrete branch). -/
theorem u2OnePointHeadline :
    (SpacetimeChart.retime onePointChart.toRegularPartChart fun _ => rfl).Compatible
        onePointChart.toRegularPartChart ∧
      onePointChart.toRegularPartChart.Compatible
        (SpacetimeChart.retime onePointChart.toRegularPartChart fun _ => rfl) :=
  InitialDataAttainment.compatible_of_chartwise
    (initialDataAttainment_of_isHConcentrated (onePoint_isHConcentrated univ 0))
    ordConnected_univ nontrivial_univ
    (RicciFlowSpacetime.ofChart onePointChart.toRegularPartChart
      (eq_univ_of_forall fun x => onePointChart.mem_range_toRegularPartChart univ_mem
        ⟨((0 : EuclideanSpace ℝ (Fin 0)), (x : (onePoint (univ : Set ℝ)).SpaceTime).time), rfl⟩)
      ordConnected_univ fun _ => nontrivial_univ) (fun _ => rfl)
    (fun κ hκ => by
      obtain rfl : κ = onePointChart.toRegularPartChart := hκ
      exact fun s p => onePointChart.localIsometry ⟨s, s.2.1⟩ p)
    (fun κ hκ => by
      obtain rfl : κ = onePointChart.toRegularPartChart := hκ
      exact fun J hJ => onePointChart.heat J (hJ.trans onePointChart.openTimes_subset))
    _ (mem_singleton _) _ ⟨onePointChart, rfl⟩

end Bamler.MetricFlow

namespace Bamler.SmoothFlow.ShrinkingRoundSphere

open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence

/-- **R-U1's C2: the closing sentence on the shrinking round sphere.** The one-chart competing
structure on `R` of `sphereFlow` (not the library's atlas) satisfies `hb` and `hc` (fields (3)
and (4) of `sphereChart`). The `H`-concentrated headline makes its chart, retimed (carrier `S²`),
and the restricted chart `sphereChartRestrict a` (carrier `S² \ {a}`, times `(-2, -1)`)
compatible both ways. -/
theorem u2SphereRestrictHeadline (a : S2) :
    (SpacetimeChart.retime sphereChart.toRegularPartChart fun _ => rfl).Compatible
        (sphereChartRestrict a).toRegularPartChart ∧
      (sphereChartRestrict a).toRegularPartChart.Compatible
        (SpacetimeChart.retime sphereChart.toRegularPartChart fun _ => rfl) :=
  IsHConcentrated.compatible_of_chartwise isHConcentrated_sphereFlow ordConnected_Iio
    nontrivial_Iio_zero
    (RicciFlowSpacetime.ofChart sphereChart.toRegularPartChart
      (eq_univ_of_forall fun x => sphereChart.mem_range_toRegularPartChart self_mem_nhdsWithin
        ⟨((x : sphereFlow.SpaceTime).point, (x : sphereFlow.SpaceTime).time), rfl⟩)
      ordConnected_Iio fun _ => nontrivial_Iio_zero) (fun _ => rfl)
    (fun κ hκ => by
      obtain rfl : κ = sphereChart.toRegularPartChart := hκ
      exact fun s p => sphereChart.localIsometry ⟨s, s.2.1⟩ p)
    (fun κ hκ => by
      obtain rfl : κ = sphereChart.toRegularPartChart := hκ
      exact fun J hJ => sphereChart.heat J (hJ.trans sphereChart.openTimes_subset))
    _ (mem_singleton _) _ ⟨sphereChartRestrict a, rfl⟩

end Bamler.SmoothFlow.ShrinkingRoundSphere

namespace Bamler.MetricFlow.U2Contract

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- **The frozen headline** (S-912U probe l.48–65, after the rename map), proved by the
library's; the `run_cmd` below compares the two types. -/
private
theorem InitialDataAttainment.compatible_of_chartwise (hatt : F.InitialDataAttainment)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (𝓢 : RicciFlowSpacetime I F.regularPart)
    (htime : ∀ x, 𝓢.time x = ((x : F.SpaceTime).time : ℝ))
    (hb : ∀ κ ∈ 𝓢.atlas, ∀ (s : κ.times) (p : κ.Carrier), ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      edist (κ.regularPartSlice htime s a) (κ.regularPartSlice htime s b) =
        riemannianEDistOf (I := 𝓡 κ.dim) (κ.metric s) a b)
    (hc : ∀ κ ∈ 𝓢.atlas, ∀ (J : Set ℝ) (hJ : J ⊆ κ.times), J.OrdConnected →
      (∀ t ∈ J, ∃ s ∈ J, s < t) →
      ∀ u : (F.restrict (hJ.trans κ.times_subset)).HeatFlow,
        (∃ C : ℝ, ∀ t y, |u.value t y| ≤ C) →
      ∀ v : ℝ → κ.Carrier → ℝ,
        (∀ (t : ℝ) (ht : t ∈ J) (y : κ.Carrier),
          v t y = u.value ⟨t, ht⟩ (κ.regularPartSlice htime ⟨t, hJ ht⟩ y)) →
        ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
          IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily κ.metric) v) :
    ∀ κ ∈ 𝓢.atlas, ∀ φ ∈ (hatt.regularPartSpacetime hI hIn).atlas,
      (SpacetimeChart.retime κ fun x => (htime x).symm).Compatible φ ∧
        φ.Compatible (SpacetimeChart.retime κ fun x => (htime x).symm) :=
  _root_.Bamler.MetricFlow.InitialDataAttainment.compatible_of_chartwise hatt hI hIn 𝓢 htime hb hc

/-- **The frozen `H`-concentrated headline** (S-912U probe l.69–86, after the rename map). -/
private
theorem IsHConcentrated.compatible_of_chartwise {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (𝓢 : RicciFlowSpacetime I F.regularPart)
    (htime : ∀ x, 𝓢.time x = ((x : F.SpaceTime).time : ℝ))
    (hb : ∀ κ ∈ 𝓢.atlas, ∀ (s : κ.times) (p : κ.Carrier), ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      edist (κ.regularPartSlice htime s a) (κ.regularPartSlice htime s b) =
        riemannianEDistOf (I := 𝓡 κ.dim) (κ.metric s) a b)
    (hc : ∀ κ ∈ 𝓢.atlas, ∀ (J : Set ℝ) (hJ : J ⊆ κ.times), J.OrdConnected →
      (∀ t ∈ J, ∃ s ∈ J, s < t) →
      ∀ u : (F.restrict (hJ.trans κ.times_subset)).HeatFlow,
        (∃ C : ℝ, ∀ t y, |u.value t y| ≤ C) →
      ∀ v : ℝ → κ.Carrier → ℝ,
        (∀ (t : ℝ) (ht : t ∈ J) (y : κ.Carrier),
          v t y = u.value ⟨t, ht⟩ (κ.regularPartSlice htime ⟨t, hJ ht⟩ y)) →
        ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
          IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily κ.metric) v) :
    ∀ κ ∈ 𝓢.atlas, ∀ φ ∈ (hF.regularPartSpacetime hI hIn).atlas,
      (SpacetimeChart.retime κ fun x => (htime x).symm).Compatible φ ∧
        φ.Compatible (SpacetimeChart.retime κ fun x => (htime x).symm) :=
  _root_.Bamler.MetricFlow.IsHConcentrated.compatible_of_chartwise hF hI hIn 𝓢 htime hb hc

/-- **The frozen union corollary** (S-912U probe l.91–109, after the rename map). -/
private
theorem IsHConcentrated.exists_union_of_chartwise {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (𝓢 : RicciFlowSpacetime I F.regularPart)
    (htime : ∀ x, 𝓢.time x = ((x : F.SpaceTime).time : ℝ))
    (hb : ∀ κ ∈ 𝓢.atlas, ∀ (s : κ.times) (p : κ.Carrier), ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      edist (κ.regularPartSlice htime s a) (κ.regularPartSlice htime s b) =
        riemannianEDistOf (I := 𝓡 κ.dim) (κ.metric s) a b)
    (hc : ∀ κ ∈ 𝓢.atlas, ∀ (J : Set ℝ) (hJ : J ⊆ κ.times), J.OrdConnected →
      (∀ t ∈ J, ∃ s ∈ J, s < t) →
      ∀ u : (F.restrict (hJ.trans κ.times_subset)).HeatFlow,
        (∃ C : ℝ, ∀ t y, |u.value t y| ≤ C) →
      ∀ v : ℝ → κ.Carrier → ℝ,
        (∀ (t : ℝ) (ht : t ∈ J) (y : κ.Carrier),
          v t y = u.value ⟨t, ht⟩ (κ.regularPartSlice htime ⟨t, hJ ht⟩ y)) →
        ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
          IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily κ.metric) v) :
    ∃ 𝓣 : RicciFlowSpacetime I F.regularPart,
      ∃ h𝓣 : ∀ x, 𝓣.time x = ((x : F.SpaceTime).time : ℝ),
        (∀ κ ∈ 𝓢.atlas, SpacetimeChart.retime κ (fun x => (h𝓣 x).trans (htime x).symm) ∈ 𝓣.atlas) ∧
        ∀ φ ∈ (hF.regularPartSpacetime hI hIn).atlas, SpacetimeChart.retime φ h𝓣 ∈ 𝓣.atlas :=
  _root_.Bamler.MetricFlow.IsHConcentrated.exists_union_of_chartwise hF hI hIn 𝓢 htime hb hc

end Bamler.MetricFlow.U2Contract

open Lean in
run_cmd do
  let env ← getEnv
  let get (n : Name) : Elab.Command.CommandElabM ConstantInfo := do
    let some c := env.find? n | throwError "contract check: {n} is missing"
    return c
  let ns := `Bamler.MetricFlow
  for n in [`InitialDataAttainment.compatible_of_chartwise,
      `IsHConcentrated.compatible_of_chartwise, `IsHConcentrated.exists_union_of_chartwise] do
    let lib ← get (ns ++ n)
    let fr ← get (mkPrivateName env (ns ++ `U2Contract ++ n))
    unless lib.type == fr.type do
      throwError "contract check: the type of {lib.name} differs from the frozen text"
    unless lib.type.equal fr.type do
      throwError "contract check: a binder name or annotation of {lib.name} differs (Expr.equal)"
    unless lib.levelParams == fr.levelParams do
      throwError "contract check: the universe parameters of {lib.name} differ"
  let a ← get (ns ++ `InitialDataAttainment.compatible_of_chartwise)
  let b ← get (ns ++ `IsHConcentrated.compatible_of_chartwise)
  unless a.type != b.type do
    throwError "contract check: negative control failed (the two headlines have one type)"

end
