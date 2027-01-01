/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.Kernel
import RicciFlow.Analysis.Heat.EvolvingLocallySmooth
import RicciFlow.Bamler.MetricFlow.SmoothFlowEvolvingConcentration
import RicciFlow.Bamler.MetricFlow.SmoothFlowEvolvingConjugate
import RicciFlow.Bamler.MetricFlow.SmoothFlowEvolvingIntervalTopology
import RicciFlow.Bamler.MetricFlow.ShrinkingSolitonLocallySmooth

/-!
# The evolving Theorem 3.36 and Example 3.44 from the compact evolving heat-kernel theorem

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36
(`Thm_superRF_metric_flow`) for evolving super Ricci flows, and Example 3.44 (compact gradient
shrinking solitons). The evolving theorems of `SmoothFlowEvolving*` and
`ShrinkingSoliton*` are conditional on the heat-kernel contract
`RicciFlow.Analysis.Heat.Evolving.IsEvolvingHeatKernel` (or its existence form
`CompactEvolvingHeatKernelConclusion`). This file discharges that condition with the compact
evolving heat-kernel theorem `RicciFlow.Analysis.Heat.Evolving.exists_unique_evolving_heat_kernel`
(KernelFoundations, Peng Lu), applied as a theorem, not assumed.

## Hypotheses

That theorem assumes local smooth extendibility `MetricFamilyLocallySmoothOn g a b` of the metric
across the closed slab `[a, b]`. Closed-slab smoothness `MetricFamilySmoothOn`, the hypothesis of
the conditional theorems, is weaker: it gives only continuity at the endpoint times. So the
results below ASSUME local smooth extendibility on every compact slab and DERIVE the
closed-slab hypothesis (`MetricFamilyLocallySmoothOn.metricFamilySmoothOn`). On an open set of
times the two hypotheses agree (`forall_metricFamilyLocallySmoothOn_of_isOpen`), so there the
conditional hypotheses suffice.

Scope relative to the paper: the manifold is compact, boundaryless, of positive dimension and
CONNECTED (the contract asks for a strictly positive kernel, false on a disconnected manifold).
At a closed endpoint of the set of times, local smooth extendibility asks for a smooth extension
beyond that endpoint; it agrees with one-sided smoothness up to the endpoint by the Seeley
extension theorem, which is not formalized here.

## Kernel adapters (`RicciFlow.Analysis.Heat.Evolving`)

- `compactEvolvingHeatKernelConclusion_of_locallySmooth`: the heat-kernel theorem for every pair
  of times; when `b ≤ a` the contract is vacuous.
- `heatKernelOfLocallySmooth`, `heatKernelOverOfLocallySmooth`: one chosen heat kernel on a slab,
  and one kernel on every compact slab of an order-connected set of times.
- `eq_heatKernelOverOfLocallySmooth`: on `s < t` the chosen kernel agrees with every kernel with
  the contract on every compact slab, so it does not depend on the choice;
  `eq_heatKernelOverOfLocallySmooth_of_isEvolvingHeatKernel` assumes the contract only on the
  slab `[s, t]`.
- `metricFamilyLocallySmoothOn_const`: a constant family is locally smoothly extendible.

## Theorem 3.36, evolving case (`Bamler.SmoothFlow`)

Over a slab `[a, b]` and over an arbitrary order-connected set of times `J`:
- first assertion (the metric flow, its rows `K(x,t;·,s) dg_s`) and (B) `H_n`-concentration;
- the heat-flow correspondence and the conjugate-heat-flow correspondence;
- the natural topology is the product topology.

On the slab, the first assertion and (B) are
`exists_evolvingMetricFlowOfSuperRicciFlow_of_locallySmooth`,
`exists_isHConcentrated_evolvingMetricFlowOfSuperRicciFlow_of_locallySmooth` and
`isHConcentrated_evolvingMetricFlowOfSuperRicciFlow_of_locallySmooth`; their primed names (before
2026-11-01) are deprecated aliases.

## Example 3.44

`shrinkerFlow_exists_isMetricSoliton_shrinkerPotential`: on a compact gradient shrinking soliton
normalized by `∫ (4π)^{-n/2} e^{-f} dg = 1`, the metric flow of `g_t = |t| Φ_{-log|t|}^* g`,
`t < 0`, is a metric soliton with potential `(4π|t|)^{-n/2} e^{-f_t} dg_t`, the only conjugate
heat flow invariant under the self-similarities. No further hypothesis remains.
-/

open Bundle Set Filter MeasureTheory ProbabilityTheory
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry (gradientRicciSoliton)
open DifferentialGeometry.Geometry.Curvature (RealTimeInterval MetricFamilySmoothOn)
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Analysis.Heat.Evolving

section Open

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ℝ → SmoothRiemannianMetric I M}

/-- **On an open set of times, closed-slab smoothness gives local smooth extendibility.** If `g`
is `MetricFamilySmoothOn` on every compact slab of an open order-connected `J`, then `g` is
locally smoothly extendible on every compact slab of `J`: the extension is `g` itself, which is
jointly smooth on the open neighbourhood `J × M` of the slab. -/
theorem forall_metricFamilyLocallySmoothOn_of_isOpen {J : Set ℝ} (hJo : IsOpen J)
    (hJ : J.OrdConnected)
    (hg : ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
      MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g) :
    ∀ c ∈ J, ∀ d ∈ J, c ≤ d → MetricFamilyLocallySmoothOn g c d := by
  have hsmooth := contMDiffOn_of_forall_metricFamilySmoothOn hJo fun c d hcd hsub =>
    hg c (hsub (left_mem_Icc.mpr hcd.le)) d (hsub (right_mem_Icc.mpr hcd.le)) hcd.le
  exact fun c hc d hd _ => .of_contMDiffOn hsmooth
    ((hJo.prod isOpen_univ).mem_nhdsSet.2 (prod_mono (hJ.out hc hd) subset_rfl))

/-- Slab-wise local smooth extendibility over `J` gives slab-wise closed-slab smoothness, the
smoothness hypothesis of the evolving theorems over `J`. -/
theorem metricFamilySmoothOn_of_forall_locallySmooth {J : Set ℝ}
    (hloc : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → MetricFamilyLocallySmoothOn g c d) :
    ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d, MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g :=
  fun c hc d hd hcd => (hloc c hc d hd hcd).metricFamilySmoothOn hcd

omit [FiniteDimensional ℝ E] in
/-- **A constant metric family is locally smoothly extendible on every slab**: the metric tensor
`(t, x) ↦ g(x)` is jointly smooth on all of `ℝ × M`. -/
theorem metricFamilyLocallySmoothOn_const (g₀ : SmoothRiemannianMetric I M) (a b : ℝ) :
    MetricFamilyLocallySmoothOn (fun _ : ℝ => g₀) a b :=
  .of_contMDiffOn (U := univ) (g₀.contMDiff.comp contMDiff_snd).contMDiffOn
    (Filter.univ_mem' fun _ => trivial)

end Open

section Existence

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [ConnectedSpace M] in
/-- On a degenerate slab, `b ≤ a`, every field of the evolving heat-kernel contract quantifies
over an empty set of times. -/
private theorem isEvolvingHeatKernel_of_le {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
    (hba : b ≤ a) (K : KernelFunction M) : IsEvolvingHeatKernel g a b K := by
  have hno : ∀ s t : ℝ, a ≤ s → s < t → t ≤ b → False := fun s t has hst htb =>
    (not_lt.mpr hba) (has.trans_lt (hst.trans_le htb))
  have hIco : ∀ s ∈ Ico a b, False := fun s hs => (not_lt.mpr hba) (hs.1.trans_lt hs.2)
  exact
    { smooth := fun p hp => (hno _ _ hp.1 hp.2.1 hp.2.2).elim
      positive := fun s t has hst htb => (hno s t has hst htb).elim
      forward := fun s t has hst htb => (hno s t has hst htb).elim
      adjoint := fun s t has hst htb => (hno s t has hst htb).elim
      integrableEarlier := fun s t has hst htb => (hno s t has hst htb).elim
      integrableLater := fun s t has hst htb => (hno s t has hst htb).elim
      mass := fun s t has hst htb => (hno s t has hst htb).elim
      composition := fun s r t has hsr hrt htb => (hno s t has (hsr.trans hrt) htb).elim
      solvesContinuousData := fun s hs => (hIco s hs).elim
      uniqueContinuousData := fun s hs => (hIco s hs).elim
      smoothPositiveTimeData := fun s hs => (hIco s hs).elim
      uniformInitial := fun s hs => (hIco s hs).elim
      smoothInitial := fun s hs => (hIco s hs).elim
      weakEarlier := fun t ht => ((not_lt.mpr hba) (ht.1.trans_le ht.2)).elim
      weakLater := fun s hs => (hIco s hs).elim }

/-- **The compact evolving heat-kernel theorem for every pair of times.** For `a < b` this is
`exists_unique_evolving_heat_kernel`; for `b ≤ a` the contract is vacuous and its uniqueness
domain is empty. -/
theorem compactEvolvingHeatKernelConclusion_of_locallySmooth
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hg : MetricFamilyLocallySmoothOn g a b) :
    CompactEvolvingHeatKernelConclusion g a b := by
  rcases lt_or_ge a b with hab | hba
  · exact exists_unique_evolving_heat_kernel a b hab g hg
  · exact ⟨fun _ _ _ _ => 0, isEvolvingHeatKernel_of_le hba _, fun _ _ p hp =>
      ((not_lt.mpr hba) (hp.1.trans_lt (hp.2.1.trans_le hp.2.2))).elim⟩

/-- A heat kernel of a locally smoothly extendible family exists on every slab. -/
theorem exists_isEvolvingHeatKernel_of_locallySmooth
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hg : MetricFamilyLocallySmoothOn g a b) :
    ∃ K : KernelFunction M, IsEvolvingHeatKernel g a b K :=
  let ⟨K, hK, _⟩ := compactEvolvingHeatKernelConclusion_of_locallySmooth g hg
  ⟨K, hK⟩

/-- One chosen heat kernel of a locally smoothly extendible family on `[a, b]`. It is unique on
the kernel domain `a ≤ s < t ≤ b`. -/
def heatKernelOfLocallySmooth (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (hg : MetricFamilyLocallySmoothOn g a b) : KernelFunction M :=
  (exists_isEvolvingHeatKernel_of_locallySmooth g hg).choose

theorem isEvolvingHeatKernel_heatKernelOfLocallySmooth
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ) (hg : MetricFamilyLocallySmoothOn g a b) :
    IsEvolvingHeatKernel g a b (heatKernelOfLocallySmooth g a b hg) :=
  (exists_isEvolvingHeatKernel_of_locallySmooth g hg).choose_spec

/-- **One heat kernel on every compact slab of an order-connected set of times.** -/
theorem exists_forall_isEvolvingHeatKernel_of_locallySmooth
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} (hJ : J.OrdConnected)
    (hloc : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → MetricFamilyLocallySmoothOn g c d) :
    ∃ K : KernelFunction M, ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsEvolvingHeatKernel g c d K :=
  exists_isEvolvingHeatKernel_of_ordConnected hJ
    (metricFamilySmoothOn_of_forall_locallySmooth hloc)
    fun c hc d hd hcd => exists_isEvolvingHeatKernel_of_locallySmooth g (hloc c hc d hd hcd)

/-- One chosen kernel satisfying the heat-kernel contract on every compact slab of `J`. -/
def heatKernelOverOfLocallySmooth (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hJ : J.OrdConnected)
    (hloc : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → MetricFamilyLocallySmoothOn g c d) : KernelFunction M :=
  (exists_forall_isEvolvingHeatKernel_of_locallySmooth hJ hloc).choose

theorem forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : J.OrdConnected)
    (hloc : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → MetricFamilyLocallySmoothOn g c d) :
    ∀ c ∈ J, ∀ d ∈ J, c ≤ d →
      IsEvolvingHeatKernel g c d (heatKernelOverOfLocallySmooth g hJ hloc) :=
  (exists_forall_isEvolvingHeatKernel_of_locallySmooth hJ hloc).choose_spec

/-- **The chosen kernel does not depend on the choice, slab form**: for `s < t` in `J`, every
kernel with the heat-kernel contract on the single slab `[s, t]` agrees with
`heatKernelOverOfLocallySmooth` at the times `t` and `s`. This is the uniqueness clause of
`exists_unique_evolving_heat_kernel` on the slab `[s, t]`. -/
theorem eq_heatKernelOverOfLocallySmooth_of_isEvolvingHeatKernel
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : J.OrdConnected)
    (hloc : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → MetricFamilyLocallySmoothOn g c d)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s < t)
    (K : KernelFunction M) (hK : IsEvolvingHeatKernel g s t K) (x y : M) :
    K x t y s = heatKernelOverOfLocallySmooth g hJ hloc x t y s := by
  obtain ⟨_, -, huniq⟩ := exists_unique_evolving_heat_kernel s t hst g (hloc s hs t ht hst.le)
  have hp : ((t, x), (s, y)) ∈ kernelDomain M s t := ⟨le_rfl, hst, le_rfl⟩
  exact (huniq K hK hp).trans
    (huniq _ (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hJ hloc s hs t ht
      hst.le) hp).symm

/-- **The chosen kernel does not depend on the choice**: on `s < t` in `J`, every kernel with the
heat-kernel contract on every compact slab of `J` agrees with `heatKernelOverOfLocallySmooth`. This
is the uniqueness clause of `exists_unique_evolving_heat_kernel` on the slab `[s, t]`; only that
slab is used (`eq_heatKernelOverOfLocallySmooth_of_isEvolvingHeatKernel`). -/
theorem eq_heatKernelOverOfLocallySmooth (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hJ : J.OrdConnected)
    (hloc : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → MetricFamilyLocallySmoothOn g c d)
    (K : KernelFunction M) (hK : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsEvolvingHeatKernel g c d K)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s < t) (x y : M) :
    K x t y s = heatKernelOverOfLocallySmooth g hJ hloc x t y s :=
  eq_heatKernelOverOfLocallySmooth_of_isEvolvingHeatKernel g hJ hloc hs ht hst K
    (hK s hs t ht hst.le) x y

end Existence

end RicciFlow.Analysis.Heat.Evolving

namespace Bamler.SmoothFlow

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}

attribute [local instance] borelOf

section Slab

/-- **Journal Theorem 3.36, first assertion, evolving case, unconditional.** Let `g_t` be a super
Ricci flow on `[a, b]` on a compact connected boundaryless manifold, locally smoothly extendible
across the closed slab. Then a heat kernel `K` of `g` exists, and the length-metric slices of
`g_t` with the conjugate heat-kernel measures `K(x,t;·,s) dg_s` form a metric flow over
`[a, b]`. -/
theorem exists_evolvingMetricFlowOfSuperRicciFlow_of_locallySmooth (hab : a ≤ b)
    (hloc : MetricFamilyLocallySmoothOn g a b) (hsrf : IsSuperRicciFlowOn g (Ioo a b)) :
    ∃ (K : KernelFunction M) (hK : IsEvolvingHeatKernel g a b K),
      (∀ t, (evolvingMetricFlowOfSuperRicciFlow hab (hloc.metricFamilySmoothOn hab) hK
        hsrf).Slice t = RiemannianSlice (g t)) ∧
      ∀ (s t : Icc a b) (hst : s < t) (x : M) (A : Set M),
        (evolvingMetricFlowOfSuperRicciFlow hab (hloc.metricFamilySmoothOn hab) hK
          hsrf).kernel s t hst.le x A =
          ∫⁻ y in A, ENNReal.ofReal (K x t y s) ∂sliceVolume g s :=
  exists_evolvingMetricFlowOfSuperRicciFlow hab (hloc.metricFamilySmoothOn hab)
    (compactEvolvingHeatKernelConclusion_of_locallySmooth g hloc) hsrf

/-- **Journal Theorem 3.36, first assertion, evolving case, unconditional**: the former name of
`exists_evolvingMetricFlowOfSuperRicciFlow_of_locallySmooth`. -/
@[deprecated (since := "2026-11-01")]
alias exists_evolvingMetricFlowOfSuperRicciFlow'_of_locallySmooth :=
  exists_evolvingMetricFlowOfSuperRicciFlow_of_locallySmooth

/-- **Journal Theorem 3.36(B), evolving case, unconditional: `H_n`-concentration**,
`H_n = (n - 1)π²/2 + 4`, of the metric flow of a heat kernel, which exists. -/
theorem exists_isHConcentrated_evolvingMetricFlowOfSuperRicciFlow_of_locallySmooth
    (hab : a ≤ b) (hloc : MetricFamilyLocallySmoothOn g a b)
    (hsrf : IsSuperRicciFlowOn g (Ioo a b)) :
    ∃ (K : KernelFunction M) (hK : IsEvolvingHeatKernel g a b K),
      (evolvingMetricFlowOfSuperRicciFlow hab (hloc.metricFamilySmoothOn hab) hK
        hsrf).IsHConcentrated (bamlerHn (Module.finrank ℝ E)) :=
  exists_isHConcentrated_evolvingMetricFlowOfSuperRicciFlow hab (hloc.metricFamilySmoothOn hab)
    (compactEvolvingHeatKernelConclusion_of_locallySmooth g hloc) hsrf

/-- **Journal Theorem 3.36(B), evolving case, unconditional**: the former name of
`exists_isHConcentrated_evolvingMetricFlowOfSuperRicciFlow_of_locallySmooth`. -/
@[deprecated (since := "2026-11-01")]
alias exists_isHConcentrated_evolvingMetricFlowOfSuperRicciFlow'_of_locallySmooth :=
  exists_isHConcentrated_evolvingMetricFlowOfSuperRicciFlow_of_locallySmooth

/-- **Journal Theorem 3.36(B) for the chosen heat kernel**: the metric flow built from
`heatKernelOfLocallySmooth` is `H_n`-concentrated. -/
theorem isHConcentrated_evolvingMetricFlowOfSuperRicciFlow_of_locallySmooth (hab : a ≤ b)
    (hloc : MetricFamilyLocallySmoothOn g a b) (hsrf : IsSuperRicciFlowOn g (Ioo a b)) :
    (evolvingMetricFlowOfSuperRicciFlow hab (hloc.metricFamilySmoothOn hab)
      (isEvolvingHeatKernel_heatKernelOfLocallySmooth g a b hloc) hsrf).IsHConcentrated
        (bamlerHn (Module.finrank ℝ E)) :=
  isHConcentrated_evolvingMetricFlowOfSuperRicciFlow_bamlerHn hab (hloc.metricFamilySmoothOn hab)
    (isEvolvingHeatKernel_heatKernelOfLocallySmooth g a b hloc) hsrf

/-- **Journal Theorem 3.36(B) for the chosen heat kernel**: the former name of
`isHConcentrated_evolvingMetricFlowOfSuperRicciFlow_of_locallySmooth`. -/
@[deprecated (since := "2026-11-01")]
alias isHConcentrated_evolvingMetricFlowOfSuperRicciFlow'_of_locallySmooth :=
  isHConcentrated_evolvingMetricFlowOfSuperRicciFlow_of_locallySmooth

/-- **Journal Theorem 3.36, heat-flow correspondence, evolving case, unconditional, on a slab.**
For `J ⊆ [a, b]` order-connected without least element, a family `v` is the restriction to `J` of
a heat flow on the metric flow of the chosen heat kernel if and only if `v` solves
`∂_t v = Δ_{g_t} v` classically on every closed interval `[c, d] ⊆ J`. -/
theorem exists_evolvingHeatFlow_iff_of_locallySmooth (hab : a ≤ b)
    (hloc : MetricFamilyLocallySmoothOn g a b) (hsrf : IsSuperRicciFlowOn g (Ioo a b))
    {J : Set ℝ} (hJ : J ⊆ Icc a b) (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t) (hJc : J.OrdConnected)
    (v : ℝ → M → ℝ) :
    (∃ u : (evolvingFlowOn hab (hloc.metricFamilySmoothOn hab)
        (isEvolvingHeatKernel_heatKernelOfLocallySmooth g a b hloc) hsrf hJ).HeatFlow,
        ∀ t : J, u.value t = v t) ↔
      ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
        IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily g) v :=
  exists_evolvingHeatFlow_iff (isEvolvingHeatKernel_heatKernelOfLocallySmooth g a b hloc) hJl hJc v

/-- **Journal Theorem 3.36, conjugate-heat-flow correspondence, evolving case, unconditional, on
a slab.** For `J ⊆ [a, b]` order-connected without greatest element, a family of probability
measures `μ_t` is a conjugate heat flow on the metric flow of the chosen heat kernel if and only
if `μ_t = v_t dg_t` for a nonnegative classical solution `v` of the conjugate heat equation on
every closed interval `[c, d] ⊆ J`. -/
theorem exists_evolvingConjugateHeatFlow_iff_of_locallySmooth (hab : a ≤ b)
    (hloc : MetricFamilyLocallySmoothOn g a b) (hsrf : IsSuperRicciFlowOn g (Ioo a b))
    {J : Set ℝ} (hJ : J ⊆ Icc a b) (hJr : ∀ s ∈ J, ∃ t ∈ J, s < t) (hJc : J.OrdConnected)
    (μ : J → ProbabilityMeasure M) :
    (∃ ν : (evolvingFlowOn hab (hloc.metricFamilySmoothOn hab)
        (isEvolvingHeatKernel_heatKernelOfLocallySmooth g a b hloc) hsrf hJ).ConjugateHeatFlow,
        ∀ t, evolvingConjugateMeasure ν t = μ t) ↔
      ∃ v : ℝ → M → ℝ, (∀ t ∈ J, ∀ x, 0 ≤ v t x) ∧
        (∀ t : J, (μ t : Measure M) =
          (sliceVolume g t).withDensity (fun x => ENNReal.ofReal (v t x))) ∧
        ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsConjugateHeatOn g c d v :=
  exists_evolvingConjugateHeatFlow_iff (isEvolvingHeatKernel_heatKernelOfLocallySmooth g a b hloc)
    hJr hJc μ

/-- **Journal Theorem 3.36, last assertion, evolving case, unconditional, on a slab.** If every
time of `J ⊆ [a, b]` is a left-accumulation time of `J`, the natural topology of the metric flow
of the chosen heat kernel over `J` is the product topology of `M × J`. -/
def evolvingSpaceTimeHomeomorphOfLocallySmooth (hab : a ≤ b)
    (hloc : MetricFamilyLocallySmoothOn g a b) (hsrf : IsSuperRicciFlowOn g (Ioo a b))
    {J : Set ℝ} (hJ : J ⊆ Icc a b) (hJl : ∀ t ∈ J, MetricFlow.IsLeftAccumulationTime J t) :
    (evolvingFlowOn hab (hloc.metricFamilySmoothOn hab)
      (isEvolvingHeatKernel_heatKernelOfLocallySmooth g a b hloc) hsrf hJ).SpaceTime ≃ₜ M × J :=
  evolvingSpaceTimeHomeomorph (isEvolvingHeatKernel_heatKernelOfLocallySmooth g a b hloc) hJl

end Slab

section Interval

/-- **Journal Theorem 3.36, first assertion and (B), over an arbitrary interval of times,
unconditional.** Let `J` be order-connected, `g` locally smoothly extendible on every compact
slab of `J`, with `∂ₜg ≥ -2 Ric` at interior times. Then one kernel `K` is a heat kernel on every
compact slab of `J`, its metric flow over `J` has rows `K(x,t;·,s) dg_s`, and that flow is
`H_n`-concentrated. -/
theorem exists_isHConcentrated_evolvingMetricFlowOfSuperRicciFlowOn_of_locallySmooth
    {J : Set ℝ} (hJ : J.OrdConnected)
    (hloc : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → MetricFamilyLocallySmoothOn g c d)
    (hsrf : IsSuperRicciFlowOn g (interior J)) :
    ∃ (K : KernelFunction M) (hK : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsEvolvingHeatKernel g c d K),
      (∀ (s t : J) (hst : s < t) (x : M) (A : Set M),
        (evolvingMetricFlowOfSuperRicciFlowOn hJ
          (metricFamilySmoothOn_of_forall_locallySmooth hloc) hK hsrf).kernel s t hst.le x A =
          ∫⁻ y in A, ENNReal.ofReal (K x t y s) ∂sliceVolume g s) ∧
      (evolvingMetricFlowOfSuperRicciFlowOn hJ
        (metricFamilySmoothOn_of_forall_locallySmooth hloc) hK hsrf).IsHConcentrated
          (bamlerHn (Module.finrank ℝ E)) :=
  exists_isHConcentrated_evolvingMetricFlowOfSuperRicciFlowOn hJ
    (metricFamilySmoothOn_of_forall_locallySmooth hloc)
    (fun c hc d hd hcd =>
      compactEvolvingHeatKernelConclusion_of_locallySmooth g (hloc c hc d hd hcd)) hsrf

/-- **Journal Theorem 3.36(B) over an interval of times for the chosen kernel.** -/
theorem isHConcentrated_evolvingMetricFlowOfSuperRicciFlowOn_of_locallySmooth
    {J : Set ℝ} (hJ : J.OrdConnected)
    (hloc : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → MetricFamilyLocallySmoothOn g c d)
    (hsrf : IsSuperRicciFlowOn g (interior J)) :
    (evolvingMetricFlowOfSuperRicciFlowOn hJ (metricFamilySmoothOn_of_forall_locallySmooth hloc)
      (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hJ hloc)
        hsrf).IsHConcentrated (bamlerHn (Module.finrank ℝ E)) :=
  isHConcentrated_evolvingMetricFlowOfSuperRicciFlowOn_bamlerHn hJ
    (metricFamilySmoothOn_of_forall_locallySmooth hloc)
    (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hJ hloc) hsrf

/-- **Journal Theorem 3.36, first assertion and (B), over an open interval of times, with the
hypotheses of the conditional theorem only.** On an open order-connected `J`, closed-slab
smoothness on every compact slab gives local smooth extendibility, so no heat-kernel hypothesis
remains in `exists_isHConcentrated_evolvingMetricFlowOfSuperRicciFlowOn`. -/
theorem exists_isHConcentrated_evolvingMetricFlowOfSuperRicciFlowOn_of_isOpen
    {J : Set ℝ} (hJ : J.OrdConnected) (hJo : IsOpen J)
    (hg : ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
      MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g)
    (hsrf : IsSuperRicciFlowOn g (interior J)) :
    ∃ (K : KernelFunction M) (hK : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsEvolvingHeatKernel g c d K),
      (∀ (s t : J) (hst : s < t) (x : M) (A : Set M),
        (evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf).kernel s t hst.le x A =
          ∫⁻ y in A, ENNReal.ofReal (K x t y s) ∂sliceVolume g s) ∧
      (evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf).IsHConcentrated
        (bamlerHn (Module.finrank ℝ E)) :=
  exists_isHConcentrated_evolvingMetricFlowOfSuperRicciFlowOn hJ hg
    (fun c hc d hd hcd => compactEvolvingHeatKernelConclusion_of_locallySmooth g
      (forall_metricFamilyLocallySmoothOn_of_isOpen hJo hJ hg c hc d hd hcd)) hsrf

/-- **Journal Theorem 3.36, heat-flow correspondence, evolving case, over an arbitrary interval
of times, unconditional.** For `J` order-connected without least element, a family `v` is the
restriction to `J` of a heat flow on the metric flow over `J` of the chosen kernel if and only
if `v` solves `∂_t v = Δ_{g_t} v` classically on every closed interval `[c, d] ⊆ J`. -/
theorem exists_heatFlow_evolvingMetricFlowOfSuperRicciFlowOn_iff_of_locallySmooth
    {J : Set ℝ} (hJ : J.OrdConnected)
    (hloc : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → MetricFamilyLocallySmoothOn g c d)
    (hsrf : IsSuperRicciFlowOn g (interior J)) (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (v : ℝ → M → ℝ) :
    (∃ u : (evolvingMetricFlowOfSuperRicciFlowOn hJ
        (metricFamilySmoothOn_of_forall_locallySmooth hloc)
        (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hJ hloc) hsrf).HeatFlow,
        ∀ t : J, u.value t = v t) ↔
      ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
        IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily g) v :=
  exists_heatFlow_evolvingMetricFlowOfSuperRicciFlowOn_iff hJ
    (metricFamilySmoothOn_of_forall_locallySmooth hloc)
    (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hJ hloc) hsrf hJl v

/-- **Journal Theorem 3.36, conjugate-heat-flow correspondence, evolving case, over an arbitrary
interval of times, unconditional.** For `J` order-connected without greatest element, a family
of probability measures `μ_t` is a conjugate heat flow on the metric flow over `J` of the chosen
kernel if and only if `μ_t = v_t dg_t` for a nonnegative classical solution `v` of the conjugate
heat equation on every closed interval `[c, d] ⊆ J`. -/
theorem exists_conjugateHeatFlow_evolvingMetricFlowOfSuperRicciFlowOn_iff_of_locallySmooth
    {J : Set ℝ} (hJ : J.OrdConnected)
    (hloc : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → MetricFamilyLocallySmoothOn g c d)
    (hsrf : IsSuperRicciFlowOn g (interior J)) (hJr : ∀ s ∈ J, ∃ t ∈ J, s < t)
    (μ : J → ProbabilityMeasure M) :
    (∃ ν : (evolvingMetricFlowOfSuperRicciFlowOn hJ
        (metricFamilySmoothOn_of_forall_locallySmooth hloc)
        (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hJ hloc)
          hsrf).ConjugateHeatFlow,
        ∀ t, evolvingIntervalConjugateMeasure ν t = μ t) ↔
      ∃ v : ℝ → M → ℝ, (∀ t ∈ J, ∀ x, 0 ≤ v t x) ∧
        (∀ t : J, (μ t : Measure M) =
          (sliceVolume g t).withDensity (fun x => ENNReal.ofReal (v t x))) ∧
        ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsConjugateHeatOn g c d v :=
  exists_conjugateHeatFlow_evolvingMetricFlowOfSuperRicciFlowOn_iff hJ
    (metricFamilySmoothOn_of_forall_locallySmooth hloc)
    (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hJ hloc) hsrf hJr μ

/-- **Journal Theorem 3.36, last assertion, evolving case, over an arbitrary interval of times,
unconditional.** If every time of the order-connected `J` is a left-accumulation time of `J`,
the natural topology of the metric flow over `J` of the chosen kernel is the product topology
of `M × J`. -/
def evolvingIntervalSpaceTimeHomeomorphOfLocallySmooth {J : Set ℝ} (hJ : J.OrdConnected)
    (hloc : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → MetricFamilyLocallySmoothOn g c d)
    (hsrf : IsSuperRicciFlowOn g (interior J))
    (hJl : ∀ t ∈ J, MetricFlow.IsLeftAccumulationTime J t) :
    (evolvingMetricFlowOfSuperRicciFlowOn hJ (metricFamilySmoothOn_of_forall_locallySmooth hloc)
      (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hJ hloc) hsrf).SpaceTime ≃ₜ
      M × J :=
  evolvingIntervalSpaceTimeHomeomorph hJ (metricFamilySmoothOn_of_forall_locallySmooth hloc)
    (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hJ hloc) hsrf hJl

end Interval

section Soliton

/-- **Journal Example 3.44 with the explicit potential, unconditional.** Let `(M, g, f)` be a
compact gradient shrinking soliton, `Ric + ∇²f = g/2`, on a connected boundaryless manifold,
normalized by `∫ (4π)^{-n/2} e^{-f} dg = 1`, and `g_t = |t| φ_t^* g`, `t < 0`, its Ricci flow.
Then one kernel `K` is a heat kernel on every slab of `(-∞, 0)`, and on its metric flow
`dμ_t = (4π|t|)^{-n/2} e^{-f_t} dg_t` is a soliton potential, invariant under the
self-similarities `ψ_λ`, and the only invariant conjugate heat flow. The heat kernels come from
`exists_unique_evolving_heat_kernel`; the local smooth extendibility it needs is
`metricFamilyLocallySmoothOn_shrinkerFlow`. -/
theorem shrinkerFlow_exists_isMetricSoliton_shrinkerPotential {g₀ : SmoothRiemannianMetric I M}
    {f : C^∞⟮I, M; ℝ⟯} {hsol : gradientRicciSoliton (I := I) g₀ f 1}
    (hnorm : ∫ x, (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-f x)
      ∂riemannianVolumeMeasure I M g₀ = 1) :
    ∃ (K : KernelFunction M) (hK : ∀ s ∈ Iio (0 : ℝ), ∀ t ∈ Iio (0 : ℝ), s < t →
        IsEvolvingHeatKernel (shrinkerFlow g₀ f hsol) s t K),
      MetricFlow.IsMetricSoliton (shrinkerMetricFlow hK) (shrinkerPotential hK hnorm) ∧
        (shrinkerSelfSimilarMaps hK).IsInvariant (shrinkerPotential hK hnorm) ∧
        ∀ ν : (shrinkerMetricFlow hK).ConjugateHeatFlow,
          (shrinkerSelfSimilarMaps hK).IsInvariant ν → ν = shrinkerPotential hK hnorm :=
  shrinkerFlow_exists_isMetricSoliton_of_heatKernels hnorm
    fun c d hcd _ hloc => exists_unique_evolving_heat_kernel c d hcd _ hloc

end Soliton

end Bamler.SmoothFlow
