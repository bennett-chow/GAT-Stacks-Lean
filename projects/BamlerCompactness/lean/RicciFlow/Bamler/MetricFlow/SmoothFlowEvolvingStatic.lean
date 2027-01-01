/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.StaticEvolvingHeatKernel
import RicciFlow.Bamler.MetricFlow.SmoothFlowEvolvingConcentration
import RicciFlow.Bamler.MetricFlow.SmoothFlowEvolvingConjugate
import RicciFlow.Bamler.MetricFlow.SmoothFlowEvolvingInterval
import DifferentialGeometry.Geometry.Metric.Family.Stationary

/-!
# The evolving Theorem 3.36 (A)–(D) for static flows with `Ric ≥ 0`, unconditionally

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36,
for the constant family `g_t ≡ g` of a metric with nonnegative Ricci curvature on a compact
connected boundaryless manifold. Such a family is a super Ricci flow
(`isSuperRicciFlowOn_const_of_ricciNonneg`).

The evolving theorems (`SmoothFlowEvolving*`) are conditional only on the heat-kernel contract
`IsEvolvingHeatKernel g a b K`. For constant families that contract is a theorem: the static heat
kernel satisfies it (`isEvolvingHeatKernel_staticHeatDensity`). Every hypothesis of the evolving
theorems is therefore discharged here, which shows that the conditional chain is not vacuous.

- `metricFamilySmoothOn_const`: a constant family is smooth on every closed slab;
- (A) `evolvingMetricFlowOfSuperRicciFlow_const_kernel_apply`: the evolving metric flow of `g`
  has rows `H_g(t - s, x, ·) dg`;
- (A)+(B), existence form: `exists_isHConcentrated_evolvingMetricFlowOfSuperRicciFlow_const`,
  with the existence premise `CompactEvolvingHeatKernelConclusion` discharged;
- (B) `isHConcentrated_evolvingFlowOn_const_bamlerHn`: `H_n`-concentration over every set of
  times `J ⊆ [a, b]`;
- (C) `exists_evolvingHeatFlow_const_iff`, `exists_evolvingConjugateHeatFlow_const_iff`: heat
  flows and conjugate heat flows are classical solutions;
- (D) `evolvingSpaceTimeHomeomorphConst`: the natural topology is the product topology when every
  time of `J` is a left-accumulation time;
- (B) over an arbitrary interval of times, e.g. `(-∞, 0]`:
  `isHConcentrated_evolvingMetricFlowOfSuperRicciFlowOn_const_bamlerHn`.

The primed names of the two (A) results (before 2026-11-01) are deprecated aliases.
-/

open Set MeasureTheory
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open DifferentialGeometry DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature (RealTimeInterval MetricFamilySmoothOn
  metricFamilySmoothOn_stationary)
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Bamler.SmoothFlow

universe u

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A constant metric family is smooth on every closed time slab. -/
theorem metricFamilySmoothOn_const (g : SmoothRiemannianMetric I M) {a b : ℝ} (hab : a ≤ b) :
    MetricFamilySmoothOn (RealTimeInterval.closed a b hab) (fun _ : ℝ => g) :=
  metricFamilySmoothOn_stationary g (RealTimeInterval.closed a b hab)

end Smooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  (g : SmoothRiemannianMetric I M) {a b : ℝ}

attribute [local instance] borelOf

/-- **Journal Theorem 3.36, first assertion, for a static flow with `Ric ≥ 0`.** The evolving
metric flow of the constant family `g_t ≡ g` on `[a, b]` is built from the static heat kernel.
Its rows at `s < t` are `H_g(t - s, x, ·) dg`. -/
theorem evolvingMetricFlowOfSuperRicciFlow_const_kernel_apply (hRic : RicciNonneg g)
    (hab : a ≤ b) {s t : Icc a b} (hst : s < t) (x : M) (A : Set M) :
    (evolvingMetricFlowOfSuperRicciFlow hab (metricFamilySmoothOn_const g hab)
        (isEvolvingHeatKernel_staticHeatDensity g a b)
        (isSuperRicciFlowOn_const_of_ricciNonneg hRic (Ioo a b))).kernel s t hst.le x A =
      ∫⁻ y in A, ENNReal.ofReal (heatKernel g ((t : ℝ) - s) x y) ∂riemannianVolumeMeasure I M g :=
  evolvingMetricFlowOfSuperRicciFlow_kernel_apply hab _ _ _ hst x A

/-- **Journal Theorem 3.36, first assertion, for a static flow with `Ric ≥ 0`**: the former name
of `evolvingMetricFlowOfSuperRicciFlow_const_kernel_apply`. -/
@[deprecated (since := "2026-11-01")]
alias evolvingMetricFlowOfSuperRicciFlow'_const_kernel_apply :=
  evolvingMetricFlowOfSuperRicciFlow_const_kernel_apply

/-- **Journal Theorem 3.36, first assertion and (B), existence form, for a static flow with
`Ric ≥ 0`.** The existence premise `CompactEvolvingHeatKernelConclusion` of
`exists_isHConcentrated_evolvingMetricFlowOfSuperRicciFlow` holds for the constant family. -/
theorem exists_isHConcentrated_evolvingMetricFlowOfSuperRicciFlow_const (hRic : RicciNonneg g)
    (hab : a ≤ b) :
    ∃ (K : KernelFunction M) (hK : IsEvolvingHeatKernel (fun _ : ℝ => g) a b K),
      (evolvingMetricFlowOfSuperRicciFlow hab (metricFamilySmoothOn_const g hab) hK
        (isSuperRicciFlowOn_const_of_ricciNonneg hRic (Ioo a b))).IsHConcentrated
          (bamlerHn (Module.finrank ℝ E)) :=
  exists_isHConcentrated_evolvingMetricFlowOfSuperRicciFlow hab _
    (compactEvolvingHeatKernelConclusion_const g a b) _

/-- **Journal Theorem 3.36, first assertion and (B), existence form, for a static flow with
`Ric ≥ 0`**: the former name of
`exists_isHConcentrated_evolvingMetricFlowOfSuperRicciFlow_const`. -/
@[deprecated (since := "2026-11-01")]
alias exists_isHConcentrated_evolvingMetricFlowOfSuperRicciFlow'_const :=
  exists_isHConcentrated_evolvingMetricFlowOfSuperRicciFlow_const

/-- **Journal Theorem 3.36(B) for a static flow with `Ric ≥ 0`, unconditionally.** For every set
of times `J ⊆ [a, b]`, the evolving metric flow of the constant family `g_t ≡ g` over `J` is
`H_n`-concentrated, `H_n = (n - 1)π²/2 + 4`. -/
theorem isHConcentrated_evolvingFlowOn_const_bamlerHn (hRic : RicciNonneg g) (hab : a ≤ b)
    {J : Set ℝ} (hJ : J ⊆ Icc a b) :
    (evolvingFlowOn hab (metricFamilySmoothOn_const g hab)
        (isEvolvingHeatKernel_staticHeatDensity g a b)
        (isSuperRicciFlowOn_const_of_ricciNonneg hRic (Ioo a b)) hJ).IsHConcentrated
      (bamlerHn (Module.finrank ℝ E)) :=
  isHConcentrated_evolvingFlowOn_bamlerHn hab _ _ _ hJ

/-- **Journal Theorem 3.36, heat-flow correspondence, for a static flow with `Ric ≥ 0`.** For
`J ⊆ [a, b]` order-connected without least element, heat flows on the evolving metric flow of
`g_t ≡ g` over `J` are exactly the classical solutions of `∂_t v = Δ_g v` on every closed
`[c, d] ⊆ J`. -/
theorem exists_evolvingHeatFlow_const_iff (hRic : RicciNonneg g) (hab : a ≤ b) {J : Set ℝ}
    (hJ : J ⊆ Icc a b) (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t) (hJc : J.OrdConnected)
    (v : ℝ → M → ℝ) :
    (∃ u : (evolvingFlowOn hab (metricFamilySmoothOn_const g hab)
        (isEvolvingHeatKernel_staticHeatDensity g a b)
        (isSuperRicciFlowOn_const_of_ricciNonneg hRic (Ioo a b)) hJ).HeatFlow,
        ∀ t : J, u.value t = v t) ↔
      ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
        IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily (fun _ : ℝ => g)) v :=
  exists_evolvingHeatFlow_iff (isEvolvingHeatKernel_staticHeatDensity g a b) hJl hJc v

/-- **Journal Theorem 3.36, conjugate-heat-flow correspondence, for a static flow with
`Ric ≥ 0`.** For `J ⊆ [a, b]` order-connected without greatest element, conjugate heat flows on
the evolving metric flow of `g_t ≡ g` over `J` are exactly the families `v_t dg` with `v ≥ 0`
solving the conjugate heat equation of the constant family on every closed `[c, d] ⊆ J`. -/
theorem exists_evolvingConjugateHeatFlow_const_iff (hRic : RicciNonneg g) (hab : a ≤ b)
    {J : Set ℝ} (hJ : J ⊆ Icc a b) (hJr : ∀ s ∈ J, ∃ t ∈ J, s < t) (hJc : J.OrdConnected)
    (μ : J → ProbabilityMeasure M) :
    (∃ ν : (evolvingFlowOn hab (metricFamilySmoothOn_const g hab)
        (isEvolvingHeatKernel_staticHeatDensity g a b)
        (isSuperRicciFlowOn_const_of_ricciNonneg hRic (Ioo a b)) hJ).ConjugateHeatFlow,
        ∀ t, evolvingConjugateMeasure ν t = μ t) ↔
      ∃ v : ℝ → M → ℝ, (∀ t ∈ J, ∀ x, 0 ≤ v t x) ∧
        (∀ t : J, (μ t : Measure M) =
          (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (v t x))) ∧
        ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsConjugateHeatOn (fun _ : ℝ => g) c d v :=
  exists_evolvingConjugateHeatFlow_iff (isEvolvingHeatKernel_staticHeatDensity g a b) hJr hJc μ

/-- **Journal Theorem 3.36, last assertion, for a static flow with `Ric ≥ 0`.** If every time of
`J ⊆ [a, b]` is a left-accumulation time of `J` (for an interval: `J` is left-open), the natural
topology of the evolving metric flow of `g_t ≡ g` over `J` is the product topology on `M × J`. -/
def evolvingSpaceTimeHomeomorphConst (hRic : RicciNonneg g) (hab : a ≤ b) {J : Set ℝ}
    (hJ : J ⊆ Icc a b) (hJl : ∀ t ∈ J, MetricFlow.IsLeftAccumulationTime J t) :
    (evolvingFlowOn hab (metricFamilySmoothOn_const g hab)
      (isEvolvingHeatKernel_staticHeatDensity g a b)
      (isSuperRicciFlowOn_const_of_ricciNonneg hRic (Ioo a b)) hJ).SpaceTime ≃ₜ M × J :=
  evolvingSpaceTimeHomeomorph (isEvolvingHeatKernel_staticHeatDensity g a b) hJl

/-- **Journal Theorem 3.36(B) for a static flow with `Ric ≥ 0` over an arbitrary interval of
times, unconditionally**, e.g. `J = (-∞, 0]` or `J = ℝ`. The metric flow over `J` built from the
static heat kernel is `H_n`-concentrated. -/
theorem isHConcentrated_evolvingMetricFlowOfSuperRicciFlowOn_const_bamlerHn
    (hRic : RicciNonneg g) {J : Set ℝ} (hJ : J.OrdConnected) :
    (evolvingMetricFlowOfSuperRicciFlowOn hJ
        (fun _ _ _ _ hcd => metricFamilySmoothOn_const g hcd)
        (fun c _ d _ _ => isEvolvingHeatKernel_staticHeatDensity g c d)
        (isSuperRicciFlowOn_const_of_ricciNonneg hRic (interior J))).IsHConcentrated
      (bamlerHn (Module.finrank ℝ E)) :=
  isHConcentrated_evolvingMetricFlowOfSuperRicciFlowOn_bamlerHn hJ _ _ _

end Bamler.SmoothFlow

end
