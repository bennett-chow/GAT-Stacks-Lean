/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothFlowInitialGradient
import RicciFlow.Analysis.Heat.StaticHeatPDE
import RicciFlow.Bamler.MetricFlow.ForwardHeat

/-!
# Heat flows on the static metric flow are solutions of the heat equation

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36,
second assertion, first half ("heat flows on `𝒳` correspond to solutions to the heat equation
on `M × I`"), for the static metric flow `ricciNonnegStaticMetricFlow g hg J` of a metric with
`Ric ≥ 0` on a compact connected boundaryless manifold.

A heat flow on a metric flow (`Bamler.MetricFlow.HeatFlow`) is a family `u_t`, `t ∈ J`, with
`u_s` integrable against every row `ν_{x,t;s}` and `u_t(x) = ∫ u_s dν_{x,t;s}` for `s ≤ t`.
Classical solutions are DifferentialGeometry's `IsHeatOnStationary (RealTimeInterval.closed a b _)
g v`.

Main results:
- `isHeatOnStationary_heatFlow`: every heat flow `u` is, after any time `s ∈ J`, a classical
  solution: on every `[a, b] ⊆ J` with `s < a`, any `v` agreeing with `u` on `J` solves
  `∂_t v = Δ_g v`. In particular `contMDiff_heatFlow_value`: every non-initial slice is smooth.
  No boundedness of the data is assumed; integrability against one row suffices.
- `heatFlowOfIsHeat`: conversely, a classical solution on every closed subinterval of `J`
  restricts to a heat flow (uniqueness for the heat equation, DifferentialGeometry's maximum
  principle).
- `exists_heatFlow_iff`: **the correspondence**. If `J` is order-connected and has no least
  element (for example a left-open interval), a family `v` is the restriction of a heat flow on
  the metric flow if and only if it is a classical solution of the heat equation on every
  closed interval `[a, b] ⊆ J`.

For `J` with a least element `s₀`, the slice at `s₀` of a heat flow is only integrable, and the
statement is the restriction to `J ∩ (s₀, ∞)` given by `isHeatOnStationary_heatFlow`.
-/

open Set Filter Function MeasureTheory ProbabilityTheory
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Geometry
open DifferentialGeometry DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic (IsHeatOnStationary)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Bamler.SmoothFlow

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

attribute [local instance] borelOf

variable (g : SmoothRiemannianMetric I M) (hg : RicciNonneg g) {J : Set ℝ}

/-- A heat flow on the static metric flow evolves by the heat kernel:
`u_t(x) = ∫ u_s dν_{x,t;s}` with `ν_{x,t;s} = H_g(t - s, x, ·) dg` for `s < t`. -/
theorem heatFlow_value_eq (u : (ricciNonnegStaticMetricFlow g hg J).HeatFlow) {s t : J}
    (hst : s ≤ t) (x : M) :
    u.value t x = ∫ y, u.value s y ∂staticHeatKernel g s t x :=
  u.reproduction s t hst x

/-- A non-final slice of a heat flow on the static metric flow is integrable for the
Riemannian volume. -/
theorem heatFlow_integrable_volume (u : (ricciNonnegStaticMetricFlow g hg J).HeatFlow)
    {s t : J} (hst : s < t) :
    Integrable (u.value s : M → ℝ) (riemannianVolumeMeasure I M g) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  exact integrable_volume_of_integrable_staticHeatKernel g (Subtype.coe_lt_coe.mpr hst)
    (u.integrable s t hst.le x)

/-- **Heat flows are classical solutions.** Let `u` be a heat flow on the static metric flow and
`s ∈ J`. On every closed interval `[a, b] ⊆ J` with `s < a`, any function `v` agreeing with `u`
at the times of `J` is a classical solution of `∂_t v = Δ_g v`. -/
theorem isHeatOnStationary_heatFlow (u : (ricciNonnegStaticMetricFlow g hg J).HeatFlow)
    (s : J) {a b : ℝ} (hsa : (s : ℝ) < a) (hab : a ≤ b) (hJ : Icc a b ⊆ J) {v : ℝ → M → ℝ}
    (hv : ∀ t (ht : t ∈ J), v t = u.value ⟨t, ht⟩) :
    IsHeatOnStationary (RealTimeInterval.closed a b hab) g v := by
  have haJ : a ∈ J := hJ (left_mem_Icc.mpr hab)
  have hint := heatFlow_integrable_volume g hg u (s := s) (t := ⟨a, haJ⟩)
    (Subtype.mk_lt_mk.mpr hsa)
  refine isHeatOnStationary_congr_closed
    (isHeatOnStationary_integral_staticHeatKernel g hsa hab hint) fun t ht => funext fun x => ?_
  have htJ : t ∈ J := hJ ht
  have hst : s ≤ (⟨t, htJ⟩ : J) := Subtype.mk_le_mk.mpr (hsa.le.trans ht.1)
  rw [hv t htJ, heatFlow_value_eq g hg u hst x]

/-- **Non-initial slices of heat flows are smooth.** -/
theorem contMDiff_heatFlow_value (u : (ricciNonnegStaticMetricFlow g hg J).HeatFlow)
    {s t : J} (hst : s < t) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => u.value t x) := by
  have hint := heatFlow_integrable_volume g hg u hst
  have h := isHeatOnStationary_integral_staticHeatKernel g (Subtype.coe_lt_coe.mpr hst)
    (le_refl (t : ℝ)) hint
  have heq : (fun x : M => u.value t x) =
      fun x => ∫ y, u.value s y ∂staticHeatKernel g s t x :=
    funext fun x => heatFlow_value_eq g hg u hst.le x
  rw [heq]
  exact h.sliceSmooth t (left_mem_Icc.mpr le_rfl)

/-- **Classical solutions restrict to heat flows.** A function that is a classical solution of
the heat equation on every closed interval `[s, t]` with `s ≤ t` in `J` restricts to a heat flow
on the static metric flow. -/
def heatFlowOfIsHeat (v : ℝ → M → ℝ)
    (hv : ∀ s ∈ J, ∀ t ∈ J, ∀ hst : s ≤ t,
      IsHeatOnStationary (RealTimeInterval.closed s t hst) g v) :
    (ricciNonnegStaticMetricFlow g hg J).HeatFlow where
  value t := v t
  integrable s t hst x :=
    integrable_staticHeatKernel_of_continuous g s t
      ((hv s s.2 t t.2 hst).sliceSmooth s (left_mem_Icc.mpr hst)).continuous x
  reproduction s t hst x :=
    eq_integral_staticHeatKernel_of_isHeatOnStationary g hst (hv s s.2 t t.2 hst) x

/-- The values of `heatFlowOfIsHeat` are the given solution. -/
@[simp] theorem heatFlowOfIsHeat_value (v : ℝ → M → ℝ)
    (hv : ∀ s ∈ J, ∀ t ∈ J, ∀ hst : s ≤ t,
      IsHeatOnStationary (RealTimeInterval.closed s t hst) g v) (t : J) :
    (heatFlowOfIsHeat g hg v hv).value t = v t :=
  rfl

/-- **Journal Theorem 3.36, heat-flow correspondence, static case.** Let `J` be order-connected
with no least element (for example a left-open interval). A family `v` of functions on `M` is the
restriction to `J` of a heat flow on the static metric flow if and only if `v` is a classical
solution of the heat equation `∂_t v = Δ_g v` on every closed interval `[a, b] ⊆ J`. -/
theorem exists_heatFlow_iff (hJ : ∀ t ∈ J, ∃ s ∈ J, s < t) (hJc : J.OrdConnected)
    (v : ℝ → M → ℝ) :
    (∃ u : (ricciNonnegStaticMetricFlow g hg J).HeatFlow, ∀ t : J, u.value t = v t) ↔
      ∀ a ∈ J, ∀ b ∈ J, ∀ hab : a ≤ b,
        IsHeatOnStationary (RealTimeInterval.closed a b hab) g v := by
  constructor
  · rintro ⟨u, hu⟩ a ha b hb hab
    obtain ⟨s, hs, hsa⟩ := hJ a ha
    exact isHeatOnStationary_heatFlow g hg u ⟨s, hs⟩ hsa hab (hJc.out ha hb)
      fun t ht => (hu ⟨t, ht⟩).symm
  · intro h
    exact ⟨heatFlowOfIsHeat g hg v h, fun t => rfl⟩

end Bamler.SmoothFlow

end
