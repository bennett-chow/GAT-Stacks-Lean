/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothFlowEvolvingSmooth
import RicciFlow.Analysis.Heat.EvolvingHeatPDE
import RicciFlow.Bamler.MetricFlow.ForwardHeat

/-!
# Heat flows on the evolving metric flow are solutions of the heat equation

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36,
second assertion, first half ("heat flows on `𝒳` correspond to solutions to the heat equation
on `M × I`"), for the metric flow `evolvingMetricFlowOfSuperRicciFlow hab hg hK hsrf` of a
smooth super Ricci flow `g_t` on `[a, b]` over a compact connected boundaryless manifold.

The only analytic hypothesis is the one of the first assertion: `K` satisfies the evolving
heat-kernel contract `IsEvolvingHeatKernel g a b K` (heat-kernel existence, unproved here). The
flow is restricted to a set of times `J ⊆ [a, b]` by `MetricFlow.restrict`
(`evolvingFlowOn`); for `J = [a, b]` this is the flow itself (`evolvingFlowOn_Icc`, by `rfl`).

Classical solutions on `[c, d]` are DifferentialGeometry's
`IsHeatOn (RealTimeInterval.closed c d _) (leviCivitaFamily g) v`: `∂_t v = Δ_{g_t} v`.

Main results:
- `isHeatOn_evolvingHeatFlow`: every heat flow `u` is, after any time `s ∈ J`, a classical
  solution on every `[c, d] ⊆ J` with `s < c`; `contMDiff_evolvingHeatFlow_value`: non-initial
  slices are smooth.
  Only integrability of `u_s` against one row is used.
- `evolvingHeatFlowOfIsHeat`: conversely, a classical solution on every closed subinterval of `J`
  restricts to a heat flow (uniqueness by the compact maximum principle).
- `exists_evolvingHeatFlow_iff`: **the correspondence**, when `J` is order-connected without least
  element (for example `(a, b]`).
-/

open Set Filter Function MeasureTheory ProbabilityTheory
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature (RealTimeInterval MetricFamilySmoothOn)
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Bamler.SmoothFlow

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}

attribute [local instance] borelOf

/-- **The evolving metric flow of journal Theorem 3.36 on a set of times `J ⊆ [a, b]`**: the
metric flow `evolvingMetricFlowOfSuperRicciFlow` restricted to `J`. -/
abbrev evolvingFlowOn (hab : a ≤ b) (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g)
    (hK : IsEvolvingHeatKernel g a b K) (hsrf : IsSuperRicciFlowOn g (Ioo a b)) {J : Set ℝ}
    (hJ : J ⊆ Icc a b) : MetricFlow.{u} J :=
  (evolvingMetricFlowOfSuperRicciFlow hab hg hK hsrf).restrict hJ

/-- For `J = [a, b]` the restricted flow is the evolving metric flow itself (definitionally). -/
theorem evolvingFlowOn_Icc (hab : a ≤ b)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g)
    (hK : IsEvolvingHeatKernel g a b K) (hsrf : IsSuperRicciFlowOn g (Ioo a b)) :
    evolvingFlowOn hab hg hK hsrf (subset_refl (Icc a b)) =
      evolvingMetricFlowOfSuperRicciFlow hab hg hK hsrf :=
  rfl

variable {hab : a ≤ b} {hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g}
  (hK : IsEvolvingHeatKernel g a b K) {hsrf : IsSuperRicciFlowOn g (Ioo a b)} {J : Set ℝ}
  {hJ : J ⊆ Icc a b}

/-- A heat flow on the evolving metric flow evolves by the conjugate heat-kernel measures. -/
theorem evolvingHeatFlow_value_eq (u : (evolvingFlowOn hab hg hK hsrf hJ).HeatFlow) {s t : J}
    (hst : s ≤ t) (x : M) :
    u.value t x = ∫ y, u.value s y ∂timeKernel (sliceVolume g) K s t x :=
  u.reproduction s t hst x

/-- A non-final slice of a heat flow is integrable for the Riemannian volume. -/
theorem evolvingHeatFlow_integrable_sliceVolume (u : (evolvingFlowOn hab hg hK hsrf hJ).HeatFlow)
    {s t : J} (hst : s < t) : Integrable (fun y : M => u.value s y) (sliceVolume g s) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  exact integrable_sliceVolume_of_integrable_kernel hK (hJ s.2).1 (Subtype.coe_lt_coe.mpr hst)
    (hJ t.2).2 (u.integrable s t hst.le x)

/-- **Heat flows are classical solutions.** Let `u` be a heat flow on the evolving metric flow
over `J ⊆ [a, b]` and `s ∈ J`. On every `[c, d] ⊆ J` with `s < c`, any function `v` agreeing
with `u` at the times of `J` solves `∂_t v = Δ_{g_t} v` classically. -/
theorem isHeatOn_evolvingHeatFlow (u : (evolvingFlowOn hab hg hK hsrf hJ).HeatFlow) (s : J)
    {c d : ℝ}
    (hsc : (s : ℝ) < c) (hcd : c ≤ d) (hcdJ : Icc c d ⊆ J) {v : ℝ → M → ℝ}
    (hv : ∀ t (ht : t ∈ J), v t = u.value ⟨t, ht⟩) :
    IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily g) v := by
  have hcJ : c ∈ J := hcdJ (left_mem_Icc.mpr hcd)
  have hdb : d ≤ b := (hJ (hcdJ (right_mem_Icc.mpr hcd))).2
  have has : a ≤ s := (hJ s.2).1
  set m : ℝ := ((s : ℝ) + c) / 2 with hm
  have hsm : (s : ℝ) < m := by linarith
  have hmc : m < c := by linarith
  have hint := evolvingHeatFlow_integrable_sliceVolume hK u (s := s) (t := ⟨c, hcJ⟩)
    (Subtype.mk_lt_mk.mpr hsc)
  have hmb : m < b := hmc.trans_le (hcd.trans hdb)
  have hw := continuous_integral_kernel_mul_of_integrable hK has hsm hmb.le hint
  have hS := isHeatOn_kernelEvolution hK ⟨has.trans hsm.le, hmb⟩ hw hmc hcd hdb
  refine isHeatOn_congr_closed hS fun t ht => funext fun x => ?_
  have htJ : t ∈ J := hcdJ ht
  have hmt : m ≤ t := hmc.le.trans ht.1
  have htb : t ≤ b := ht.2.trans hdb
  have hst : s ≤ (⟨t, htJ⟩ : J) := Subtype.mk_le_mk.mpr (hsm.le.trans hmt)
  rw [hv t htJ, evolvingHeatFlow_value_eq hK u hst x,
    integral_timeKernel_semigroup hK has hsm.le hmt htb
    (integrable_kernel_of_integrable hK has (hsm.trans_le hmt) htb hint x),
    integral_timeKernel_eq_kernelEvolution hK (has.trans hsm.le) hmt htb]

/-- **Non-initial slices of heat flows are smooth.** -/
theorem contMDiff_evolvingHeatFlow_value (u : (evolvingFlowOn hab hg hK hsrf hJ).HeatFlow) {s t : J}
    (hst : s < t) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => u.value t x) := by
  have has : a ≤ s := (hJ s.2).1
  have htb : (t : ℝ) ≤ b := (hJ t.2).2
  have hst' : (s : ℝ) < t := hst
  have hint := evolvingHeatFlow_integrable_sliceVolume hK u hst
  set m : ℝ := ((s : ℝ) + t) / 2 with hm
  have hsm : (s : ℝ) < m := by linarith
  have hmt : m < t := by linarith
  have hw := continuous_integral_kernel_mul_of_integrable hK has hsm (hmt.le.trans htb) hint
  have hS := isHeatOn_kernelEvolution hK ⟨has.trans hsm.le, hmt.trans_le htb⟩ hw hmt le_rfl htb
  have heq : (fun x : M => u.value t x) = kernelEvolution g K m
      (fun z => ∫ y, u.value s y ∂timeKernel (sliceVolume g) K s m z) t := by
    funext x
    rw [evolvingHeatFlow_value_eq hK u hst.le x,
      integral_timeKernel_semigroup hK has hsm.le hmt.le htb
      (integrable_kernel_of_integrable hK has hst' htb hint x),
      integral_timeKernel_eq_kernelEvolution hK (has.trans hsm.le) hmt.le htb]
  rw [heq]
  exact hS.sliceSmooth t (left_mem_Icc.mpr le_rfl)

/-- **Classical solutions restrict to heat flows.** A function that solves `∂_t v = Δ_{g_t} v`
classically on every closed interval `[s, t]` with `s ≤ t` in `J` restricts to a heat flow on
the evolving metric flow over `J`. -/
def evolvingHeatFlowOfIsHeat (v : ℝ → M → ℝ)
    (hv : ∀ s ∈ J, ∀ t ∈ J, ∀ hst : s ≤ t,
      IsHeatOn (RealTimeInterval.closed s t hst) (leviCivitaFamily g) v) :
    (evolvingFlowOn hab hg hK hsrf hJ).HeatFlow where
  value t := v t
  integrable s t hst x := integrable_timeKernel_of_continuous hK (hJ s.2).1 hst (hJ t.2).2
    ((hv s s.2 t t.2 hst).sliceSmooth s (left_mem_Icc.mpr hst)).continuous x
  reproduction s t hst x :=
    eq_integral_timeKernel_of_isHeatOn hK (hJ s.2).1 hst (hJ t.2).2 (hv s s.2 t t.2 hst) x

/-- The values of `evolvingHeatFlowOfIsHeat` are the given solution. -/
@[simp] theorem evolvingHeatFlowOfIsHeat_value (v : ℝ → M → ℝ)
    (hv : ∀ s ∈ J, ∀ t ∈ J, ∀ hst : s ≤ t,
      IsHeatOn (RealTimeInterval.closed s t hst) (leviCivitaFamily g) v) (t : J) :
    (evolvingHeatFlowOfIsHeat (hab := hab) (hg := hg) hK (hsrf := hsrf) (hJ := hJ) v hv).value t =
      v t :=
  rfl

/-- **Journal Theorem 3.36, heat-flow correspondence, evolving case.** Let `g_t` be a smooth
super Ricci flow on `[a, b]` whose heat kernel `K` satisfies the evolving heat-kernel contract,
and let `J ⊆ [a, b]` be order-connected with no least element (for example `(a, b]`). A family
`v` of functions on `M` is the restriction to `J` of a heat flow on the evolving metric flow if
and only if `v` solves `∂_t v = Δ_{g_t} v` classically on every closed interval `[c, d] ⊆ J`. -/
theorem exists_evolvingHeatFlow_iff (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t) (hJc : J.OrdConnected)
    (v : ℝ → M → ℝ) :
    (∃ u : (evolvingFlowOn hab hg hK hsrf hJ).HeatFlow, ∀ t : J, u.value t = v t) ↔
      ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
        IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily g) v := by
  constructor
  · rintro ⟨u, hu⟩ c hc d hd hcd
    obtain ⟨s, hs, hsc⟩ := hJl c hc
    exact isHeatOn_evolvingHeatFlow hK u ⟨s, hs⟩ hsc hcd (hJc.out hc hd)
      fun t ht => (hu ⟨t, ht⟩).symm
  · intro h
    exact ⟨evolvingHeatFlowOfIsHeat hK v h, fun t => rfl⟩

end Bamler.SmoothFlow

end
