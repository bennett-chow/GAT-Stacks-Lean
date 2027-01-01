/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.EvolvingHeatPDE
import RicciFlow.Geometry.RicciFlow
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.JointRegularity

/-!
# From smooth Ricci flows to DifferentialGeometry solutions

`RicciFlow.Geometry.IsRicciFlowOn g J` (the Ricci flow predicate of Bamler's regular charts) and
DifferentialGeometry's `PDE.RicciFlow.IsSolutionOn S` (the predicate of its curvature estimates,
Shi estimates and Bernstein estimates) are different encodings of a smooth Ricci flow. This file
is the bridge from the first to the second (gap G6 of
the project notes).

## The solution data

DifferentialGeometry's `SolutionOn D` over a time interval `D` (`RealTimeInterval`: a carrier of
times, open "regular" times, an initial time) only records the metric family; the predicate
`IsSolutionOn` carries all the analysis. `toSolutionOn g D` is the solution data of the family
`g` over `D`. Its Levi-Civita family is the repository's `leviCivitaFamily g`
(`flowG_toSolutionOn`), so the heat equations `IsHeatOn _ (flowG (toSolutionOn g D))` and
`IsHeatOn _ (leviCivitaFamily g)` are the same predicate; the latter is the one in condition (4)
of `Bamler.MetricFlow.RegularChart`.

## Which slabs

`IsRicciFlowOn.isSolutionOn_closed`: for every closed slab `[c, d] ⊆ J` with `c < d`, the family
`g` is a DifferentialGeometry solution over `RealTimeInterval.closed c d`, whose carrier is
`[c, d]` and whose regular times are `(c, d)`. Nothing else is assumed: no completeness, no
compactness, any model with corners without boundary, any Hausdorff manifold.

The proof is DifferentialGeometry's `isSolutionOn_of_joint_metric`. It needs exactly:
- joint smoothness of `(t, x) ↦ g_t(x)` within `[c, d] × M`, which is the local smooth
  extendibility field `IsRicciFlowOn.locallySmooth` across `[c, d]`
  (`MetricFamilyLocallySmoothOn.contMDiffOn`);
- `∂_t g = -2 Ric` at the regular times `(c, d)`, derivatives within `[c, d]`, which is
  `IsRicciFlowOn.equation` restricted from `J` to `[c, d]`;
- unique differentiability of `[c, d]` (from `c < d`), used to derive the continuity and time
  differentiability of the scalar, Ricci and Riemann curvatures that `IsSolutionOn` bundles.

A degenerate slab `c = d` is excluded: `IsSolutionOn` asks for time derivatives of the scalar
curvature within the carrier, which carry no information on a single time.

The closed ends `c` and `d` are carrier times but not regular times of the solution. The
DifferentialGeometry estimates that need two-sided time derivatives (Shi, Bernstein) therefore
apply at times in `(c, d)`; a time `t` of `J` is regular for some slab exactly when it is an
interior point of `J`.
-/

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The DifferentialGeometry solution data `SolutionOn D` of a metric family `g` over a time
interval `D`. -/
def toSolutionOn (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval) :
    SolutionOn (I := I) (M := M) D :=
  { base := { metric := g } }

omit [FiniteDimensional ℝ E] in
@[simp] theorem toSolutionOn_base_metric (g : ℝ → SmoothRiemannianMetric I M)
    (D : RealTimeInterval) (t : ℝ) : (toSolutionOn g D).base.metric t = g t :=
  rfl

/-- The Levi-Civita family of `toSolutionOn g D` is `leviCivitaFamily g`: the heat equations of
the two coincide. -/
theorem flowG_toSolutionOn (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval) :
    flowG (toSolutionOn g D) = leviCivitaFamily g :=
  rfl

variable [T2Space M] [I.Boundaryless]

/-- **Bridge G6: a smooth Ricci flow is a DifferentialGeometry solution on every closed slab.**
If `IsRicciFlowOn g J` and `[c, d] ⊆ J` with `c < d`, then `g` is a solution
(`IsSolutionOn`) over `RealTimeInterval.closed c d`: carrier `[c, d]`, regular times `(c, d)`. -/
theorem IsRicciFlowOn.isSolutionOn_closed {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (h : IsRicciFlowOn g J) {c d : ℝ} (hcd : c < d) (hsub : Icc c d ⊆ J) :
    IsSolutionOn (toSolutionOn g (RealTimeInterval.closed c d hcd.le)) :=
  isSolutionOn_of_joint_metric _ (uniqueDiffOn_Icc hcd) g
    (h.locallySmooth c (hsub (left_mem_Icc.2 hcd.le)) d (hsub (right_mem_Icc.2 hcd.le))
      hcd.le).contMDiffOn
    (fun t ht x v w => (h.equation t (hsub (Ioo_subset_Icc_self ht)) x v w).mono hsub)

/-- **Bridge G6 on an interval of times**: for `c < d` in an interval `J`, a smooth Ricci flow on
`J` is a DifferentialGeometry solution over `RealTimeInterval.closed c d`. -/
theorem IsRicciFlowOn.isSolutionOn_closed_of_ordConnected
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} (h : IsRicciFlowOn g J)
    (hJ : J.OrdConnected) {c d : ℝ} (hc : c ∈ J) (hd : d ∈ J) (hcd : c < d) :
    IsSolutionOn (toSolutionOn g (RealTimeInterval.closed c d hcd.le)) :=
  h.isSolutionOn_closed hcd (hJ.out hc hd)

/-- Every interior time of the time set `J` of a smooth Ricci flow is a regular time of a closed
slab on which the flow is a DifferentialGeometry solution. -/
theorem IsRicciFlowOn.exists_isSolutionOn_closed_of_mem_interior
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} (h : IsRicciFlowOn g J) {t : ℝ}
    (ht : t ∈ interior J) :
    ∃ c d : ℝ, ∃ hcd : c < d, t ∈ Ioo c d ∧ Icc c d ⊆ J ∧
      IsSolutionOn (toSolutionOn g (RealTimeInterval.closed c d hcd.le)) := by
  obtain ⟨c, d, -, hnhds, hsub⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (mem_interior_iff_mem_nhds.1 ht)
  have htcd : t ∈ Ioo c d := Icc_mem_nhds_iff.1 hnhds
  exact ⟨c, d, htcd.1.trans htcd.2, htcd, hsub, h.isSolutionOn_closed (htcd.1.trans htcd.2) hsub⟩

end RicciFlow.Geometry
