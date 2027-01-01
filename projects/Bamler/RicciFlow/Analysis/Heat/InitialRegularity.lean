/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.EvolvingHeatPDE
import RicciFlow.Geometry.RicciFlow

/-!
# Local regularity of the heat equation up to the initial time (a named analytic statement)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, proof of
journal Theorem 9.12, Claim 9.12.1: "by local parabolic regularity theory (see also
Lemma 9.15), `u_1, u_2` are smooth solutions to the heat equation on their entire domains",
including the initial time `t̃`. This file names the analytic input as a `Prop`,
`LocalInitialRegularity`, over Hausdorff manifolds (`[T2Space M]`), and uses it as a visible
hypothesis of `heatInitialRegularity_of_isRicciFlowOn`, hence of
`Bamler.MetricFlow.transitionsTimeIndependent_of_localInitialRegularity`. The statement is proved
(IC-29) for every Hausdorff manifold by `heatInitialRegularity_of_metricFamilyLocallySmoothOn`
(module `InitialRegularityLocal`), and `localInitialRegularity` (module
`InitialRegularityDischarge`) proves `LocalInitialRegularity` itself; both modules import this
one, so this file cannot use them.

## The statement

`HeatInitialRegularity g t₀ b`: let `(g_t)` be a family of metrics on an `n`-manifold `M`
(not necessarily compact or complete), and `W : ℝ → M → ℝ` with
- `W` a classical solution of `∂_t W = Δ_{g_t} W` on every compact `[c, d] ⊆ (t₀, b)`
  (`IsHeatOn`, the encoding of Definition 9.11 (4));
- `W` jointly continuous on `[t₀, b) × M` (attainment of the initial data);
- `W(t₀, ·)` smooth.

Then near every point `z`, in the extended chart `e` at `z`, for some `δ, ε > 0`:
- (C1) `W(s, ·) ∘ e⁻¹` is differentiable on the ball `B(e z, ε)` for `s ∈ [t₀, t₀ + δ)`, with
  differential `D(s, y)` jointly continuous on `[t₀, t₀ + δ) × B(e z, ε)` (spatial `C¹` up to
  `t₀`);
- (C2) `∂_s W(s, ·) ∘ e⁻¹` is Lipschitz on `B(e z, ε)`, uniformly for `s ∈ (t₀, t₀ + δ)`.

This is exactly the regularity used in the proof of time independence: (C1) gives a uniform
lower Lipschitz bound for coordinate heat flows, and (C2) bounds the difference of the time
derivatives at two nearby points.

## Why the statement is true

`LocalInitialRegularity` asserts `HeatInitialRegularity g t₀ b` whenever the family `g` on a
Hausdorff manifold is smooth up to the ends of `[t₀, b]` (`MetricFamilyLocallySmoothOn g t₀ b`,
which every smooth Ricci flow `IsRicciFlowOn g J` satisfies on compact slabs of `J`). In a chart,
`∂_t - Δ_{g_t}` is
a linear, uniformly parabolic operator with coefficients smooth in `(x, t)` up to `t = t₀`. A
solution on a small cylinder `B × (t₀, t₀ + h]`, continuous on its closure, is the unique solution
of the Cauchy–Dirichlet problem with its own boundary values (maximum principle). Local Schauder
theory at the base of the cylinder, away from the lateral boundary, then shows that a solution
whose initial values are smooth is `C^∞` up to `t = t₀` on a smaller cylinder; no compatibility
condition is needed away from the corner. The sketch uses two further steps:
- **Approximation of the lateral data.** The lateral values of `W` are only continuous. They are
  approximated uniformly by smooth lateral data compatible with the smooth initial values; by
  the maximum principle the approximate solutions converge uniformly, and local estimates near
  the base that use only sup bounds of the solutions pass to the limit.
- **Higher-order bootstrap.** (C2) asks for a spatial Lipschitz bound on `∂_s W = Δ_{g_s} W`
  uniformly as `s ↓ t₀`, roughly third spatial derivatives up to `t₀`. It comes from
  bootstrapping the local estimates to higher order (differentiating the equation in space);
  the `C^{2,1}` estimate (two derivatives in space, one in time) alone does not give it.

See O. A. Ladyženskaja, V. A. Solonnikov, N. N. Ural'ceva, *Linear and quasi-linear equations of
parabolic type*, Ch. IV §10 (local estimates near the base); G. M. Lieberman, *Second order
parabolic differential equations*, Ch. IV; A. Friedman, *Partial differential equations of
parabolic type*, Ch. 3. These citations are at chapter level; theorem numbers have not been
checked. A function smooth up to `t₀` satisfies (C1) and (C2) on a small ball: its spatial
differential and `∂_t W = Δ W` extend continuously, respectively `C¹`, to `t = t₀`.

Only local smoothness of `g` near `[t₀, b] × M` is used; neither compactness nor completeness of
`M`, nor the Ricci flow equation.
-/

open Set Filter Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

noncomputable section

namespace RicciFlow.Analysis.Heat

universe u

/-- **Local regularity up to the initial time for one family of metrics.** Every `W` that solves
`∂_t W = Δ_{g_t} W` classically on compact subintervals of `(t₀, b)`, is jointly continuous on
`[t₀, b) × M` and has a smooth initial slice `W(t₀, ·)` satisfies, near every point `z`, in the
extended chart `e` at `z`: (C1) the spatial differential `D(s, y)` of `W(s, ·) ∘ e⁻¹` exists and
is jointly continuous for `s ∈ [t₀, t₀ + δ)`, `y ∈ B(e z, ε)`; (C2) `y ↦ ∂_s W(s, e⁻¹ y)` is
`L`-Lipschitz on `B(e z, ε)` for `s ∈ (t₀, t₀ + δ)`. See the module docstring. -/
def HeatInitialRegularity {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : ℝ → SmoothRiemannianMetric (𝓡 n) M) (t₀ b : ℝ) : Prop :=
  ∀ W : ℝ → M → ℝ,
    (∀ c d (hcd : c ≤ d), t₀ < c → d < b →
      IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily g) W) →
    ContinuousOn (fun q : ℝ × M => W q.1 q.2) (Ico t₀ b ×ˢ univ) →
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (W t₀) →
    ∀ z : M, ∃ δ > 0, ∃ ε > 0, ∃ L : ℝ,
      ∃ D : ℝ → EuclideanSpace ℝ (Fin n) → StrongDual ℝ (EuclideanSpace ℝ (Fin n)),
      Metric.ball (extChartAt (𝓡 n) z z) ε ⊆ (extChartAt (𝓡 n) z).target ∧
      ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) => D q.1 q.2)
        (Ico t₀ (t₀ + δ) ×ˢ Metric.ball (extChartAt (𝓡 n) z z) ε) ∧
      (∀ s ∈ Ico t₀ (t₀ + δ), ∀ y ∈ Metric.ball (extChartAt (𝓡 n) z z) ε,
        HasFDerivAt (fun y' => W s ((extChartAt (𝓡 n) z).symm y')) (D s y) y) ∧
      ∀ s ∈ Ioo t₀ (t₀ + δ), ∀ y ∈ Metric.ball (extChartAt (𝓡 n) z z) ε,
        ∀ y' ∈ Metric.ball (extChartAt (𝓡 n) z z) ε,
          |deriv (fun r => W r ((extChartAt (𝓡 n) z).symm y)) s -
            deriv (fun r => W r ((extChartAt (𝓡 n) z).symm y')) s| ≤ L * ‖y - y'‖

/-- **The named analytic statement: local parabolic regularity up to the initial time.** For
every Hausdorff `n`-manifold `M` (in universe `u`) and every family of metrics `g` that is smooth
up to the ends of `[t₀, b]` (`MetricFamilyLocallySmoothOn g t₀ b`), `t₀ < b`, the heat equation of
`g` has local regularity up to `t₀` in the sense of `HeatInitialRegularity`. This is standard
linear parabolic theory (see the module docstring). Downstream theorems take it as an explicit
hypothesis `hreg`. It is proved for every Hausdorff manifold by
`heatInitialRegularity_of_metricFamilyLocallySmoothOn` (IC-29, module `InitialRegularityLocal`);
`RicciFlow.Analysis.Heat.localInitialRegularity` (module `InitialRegularityDischarge`) proves this
definition from it and discharges every `hreg`. This file cannot import either module.

The definition carries `[T2Space M]`. The proof needs it: it uses the chart formula for the
Levi-Civita Laplacian (DifferentialGeometry's `laplacian_eq_chart_hessian_trace`; the restriction
lemmas `laplacian_restrictOpen*` also assume `T2Space`), so the version over every charted space,
including non-Hausdorff ones, is not covered. No consumer needs that version: the only consumer,
`heatInitialRegularity_of_isRicciFlowOn`, already assumes `T2Space M` and is applied to
regular-chart carriers, which are Hausdorff. -/
def LocalInitialRegularity : Prop :=
  ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] (g : ℝ → SmoothRiemannianMetric (𝓡 n) M) (t₀ b : ℝ),
    t₀ < b → MetricFamilyLocallySmoothOn g t₀ b → HeatInitialRegularity g t₀ b

/-- A smooth Ricci flow on `J` satisfies `HeatInitialRegularity` on every `[t₀, b] ⊆ J`, given
the named analytic statement `LocalInitialRegularity`. -/
theorem heatInitialRegularity_of_isRicciFlowOn (hreg : LocalInitialRegularity.{u}) {n : ℕ}
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {g : ℝ → SmoothRiemannianMetric (𝓡 n) M} {J : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g J) {t₀ b : ℝ} (ht₀ : t₀ ∈ J) (hb : b ∈ J)
    (htb : t₀ < b) : HeatInitialRegularity g t₀ b :=
  hreg n M g t₀ b htb (hg.locallySmooth t₀ ht₀ b hb htb.le)

end RicciFlow.Analysis.Heat

end
