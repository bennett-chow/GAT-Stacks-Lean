/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothFlowEvolvingConjugate
import RicciFlow.Bamler.MetricFlow.SmoothFlowEvolvingInterval
import RicciFlow.Bamler.MetricFlow.HeatFlowRestrict

/-!
# Heat flows on the evolving metric flow over an arbitrary interval of times

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36,
second assertion ("heat flows on `𝒳` correspond to solutions to the heat equation on `M × I`
and conjugate heat flows on `𝒳` correspond to measures of the form `v dg_t`, where `v` is a
solution to the conjugate heat equation"), for the metric flow
`evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf` of a super Ricci flow over an arbitrary
order-connected set of times `J`, e.g. `(a, b]` with `g` not extending to `a`, or `(-∞, 0]`.
The hypotheses are those of the first assertion over `J` (`SmoothFlowEvolvingInterval`): `g` is
smooth and `K` satisfies the evolving heat-kernel contract on every compact slab `[c, d] ⊆ J`,
and `∂ₜg ≥ -2 Ric` at interior times.

Heat flows and conjugate heat flows are conditions on pairs of times `s ≤ t`, and each pair lies
in the compact slab `[s, t] ⊆ J`. On a slab `[c, d] ⊆ J` the interval flow restricts to the slab
flow `evolvingFlowOn` (`evolvingMetricFlowOfSuperRicciFlowOn_restrict`, definitionally), so the
slab theorems of `SmoothFlowEvolvingHeat` and `SmoothFlowEvolvingConjugate` apply to the
restrictions `HeatFlow.restrict`, `ConjugateHeatFlow.restrict`.

Main results:
- `isHeatOn_heatFlow_evolvingMetricFlowOfSuperRicciFlowOn`: after any time `s ∈ J`, a heat flow
  is a classical solution of `∂_t v = Δ_{g_t} v` on every `[c, d] ⊆ J`;
- `exists_heatFlow_evolvingMetricFlowOfSuperRicciFlowOn_iff`: **the heat-flow correspondence**
  over `J` without least element;
- `conjugateHeatFlow_evolvingMetricFlowOfSuperRicciFlowOn_eq_withDensity`: for `s < t` in `J`,
  `μ_s = V dg_s` with `V(y) = ∫ K(x, t; y, s) dμ_t(x)`;
- `exists_conjugateHeatFlow_evolvingMetricFlowOfSuperRicciFlowOn_iff`: **the conjugate
  correspondence** over `J` without greatest element.

The endpoint restrictions are those of the slab theorems: at a least time of `J` a heat flow may
take any bounded measurable value (`MetricFlow.heatFlowOfInitial`), and at a greatest time a
conjugate heat flow may be any probability measure (for example a point mass).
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
  {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {J : Set ℝ}

attribute [local instance] borelOf

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [ConnectedSpace M] in
/-- A super Ricci flow at the interior times of an order-connected `J` is a super Ricci flow on
the open slab `(c, d)` between two times of `J`. -/
theorem isSuperRicciFlowOn_Ioo_of_ordConnected (hJ : J.OrdConnected)
    (hsrf : IsSuperRicciFlowOn g (interior J)) {c d : ℝ} (hc : c ∈ J) (hd : d ∈ J) :
    IsSuperRicciFlowOn g (Ioo c d) :=
  hsrf.mono (interior_maximal (Ioo_subset_Icc_self.trans (hJ.out hc hd)) isOpen_Ioo)

/-- **The slab flow of `J`.** For `c ≤ d` in `J`, the evolving metric flow of journal Theorem 3.36
on the compact slab `[c, d] ⊆ J` (`evolvingFlowOn`), restricted to a set of times `J' ⊆ [c, d]`.
-/
abbrev evolvingSlabFlowOn (hJ : J.OrdConnected)
    (hg : ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
      MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g)
    (hK : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsEvolvingHeatKernel g c d K)
    (hsrf : IsSuperRicciFlowOn g (interior J)) {c d : ℝ} (hc : c ∈ J) (hd : d ∈ J)
    (hcd : c ≤ d) {J' : Set ℝ} (hJ' : J' ⊆ Icc c d) : MetricFlow.{u} J' :=
  evolvingFlowOn hcd (hg c hc d hd hcd) (hK c hc d hd hcd)
    (isSuperRicciFlowOn_Ioo_of_ordConnected hJ hsrf hc hd) hJ'

/-- **Compatibility of the interval flow with the slab flows.** On a set of times `J'` inside a
compact slab `[c, d] ⊆ J`, the restriction of the evolving metric flow over `J` is the slab flow
(definitionally). -/
theorem evolvingMetricFlowOfSuperRicciFlowOn_restrict (hJ : J.OrdConnected)
    (hg : ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
      MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g)
    (hK : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsEvolvingHeatKernel g c d K)
    (hsrf : IsSuperRicciFlowOn g (interior J)) {c d : ℝ} (hc : c ∈ J) (hd : d ∈ J)
    (hcd : c ≤ d) {J' : Set ℝ} (hJ'J : J' ⊆ J) (hJ'cd : J' ⊆ Icc c d) :
    (evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf).restrict hJ'J =
      evolvingSlabFlowOn hJ hg hK hsrf hc hd hcd hJ'cd :=
  rfl

/-- The measure of a conjugate heat flow on the evolving metric flow over `J` at time `t`, as a
measure on the manifold. -/
abbrev evolvingIntervalConjugateMeasure {hJ : J.OrdConnected}
    {hg : ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
      MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g}
    {hK : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsEvolvingHeatKernel g c d K}
    {hsrf : IsSuperRicciFlowOn g (interior J)}
    (ν : (evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf).ConjugateHeatFlow) (t : J) :
    Measure M :=
  (ν.probability t : Measure ((evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf).Slice t))

variable {hJ : J.OrdConnected}
  {hg : ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d, MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g}
  {hK : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsEvolvingHeatKernel g c d K}
  {hsrf : IsSuperRicciFlowOn g (interior J)}

/-- The evolving metric flow over `J`, in this file. -/
local notation "𝓕" => evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf

omit [ConnectedSpace M] in
/-- The measures of a conjugate heat flow are probability measures on the manifold. -/
instance isProbabilityMeasure_evolvingIntervalConjugateMeasure (ν : (𝓕).ConjugateHeatFlow)
    (t : J) : IsProbabilityMeasure (evolvingIntervalConjugateMeasure ν t) :=
  (ν.probability t).2

section Heat

/-- **Heat flows over `J` are classical solutions.** Let `u` be a heat flow on the evolving
metric flow over `J` and `s ∈ J`. On every `[c, d]` with `s < c` and `d ∈ J`, any function `v`
agreeing with `u` at the times of `J` solves `∂_t v = Δ_{g_t} v` classically. The slab `[s, d]`
is used. -/
theorem isHeatOn_heatFlow_evolvingMetricFlowOfSuperRicciFlowOn (u : (𝓕).HeatFlow) (s : J)
    {c d : ℝ} (hsc : (s : ℝ) < c) (hcd : c ≤ d) (hd : d ∈ J) {v : ℝ → M → ℝ}
    (hv : ∀ t (ht : t ∈ J), v t = u.value ⟨t, ht⟩) :
    IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily g) v := by
  have hsd : (s : ℝ) ≤ d := hsc.le.trans hcd
  have hsub : Icc (s : ℝ) d ⊆ J := hJ.out s.2 hd
  let u' : (evolvingSlabFlowOn hJ hg hK hsrf s.2 hd hsd Subset.rfl).HeatFlow :=
    u.restrict (𝓕) hsub
  exact isHeatOn_evolvingHeatFlow (hK s s.2 d hd hsd) u' ⟨s, left_mem_Icc.mpr hsd⟩ hsc hcd
    (Icc_subset_Icc hsc.le le_rfl) fun t ht => hv t (hsub ht)

/-- **Non-initial slices of heat flows over `J` are smooth.** The slab `[s, t]` is used. -/
theorem contMDiff_heatFlow_evolvingMetricFlowOfSuperRicciFlowOn_value (u : (𝓕).HeatFlow)
    {s t : J} (hst : s < t) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => u.value t x) := by
  have hst' : (s : ℝ) ≤ t := hst.le
  let u' : (evolvingSlabFlowOn hJ hg hK hsrf s.2 t.2 hst' Subset.rfl).HeatFlow :=
    u.restrict (𝓕) (hJ.out s.2 t.2)
  exact contMDiff_evolvingHeatFlow_value (hK s s.2 t t.2 hst') u'
    (s := ⟨s, left_mem_Icc.mpr hst'⟩) (t := ⟨t, right_mem_Icc.mpr hst'⟩) hst

variable (hJ hg hK hsrf) in
/-- **Classical solutions give heat flows over `J`.** A function solving `∂_t v = Δ_{g_t} v`
classically on every closed interval `[s, t]` with `s ≤ t` in `J` restricts to a heat flow on the
evolving metric flow over `J`. Each pair of times uses the slab `[s, t]`. -/
def evolvingIntervalHeatFlowOfIsHeat (v : ℝ → M → ℝ)
    (hv : ∀ s ∈ J, ∀ t ∈ J, ∀ hst : s ≤ t,
      IsHeatOn (RealTimeInterval.closed s t hst) (leviCivitaFamily g) v) :
    (𝓕).HeatFlow where
  value t := v t
  integrable s t hst x := integrable_timeKernel_of_continuous (hK s s.2 t t.2 hst) le_rfl hst
    le_rfl ((hv s s.2 t t.2 hst).sliceSmooth s (left_mem_Icc.mpr hst)).continuous x
  reproduction s t hst x :=
    eq_integral_timeKernel_of_isHeatOn (hK s s.2 t t.2 hst) le_rfl hst le_rfl
      (hv s s.2 t t.2 hst) x

/-- The values of `evolvingIntervalHeatFlowOfIsHeat` are the given solution. -/
@[simp] theorem evolvingIntervalHeatFlowOfIsHeat_value (v : ℝ → M → ℝ)
    (hv : ∀ s ∈ J, ∀ t ∈ J, ∀ hst : s ≤ t,
      IsHeatOn (RealTimeInterval.closed s t hst) (leviCivitaFamily g) v) (t : J) :
    (evolvingIntervalHeatFlowOfIsHeat hJ hg hK hsrf v hv).value t = v t :=
  rfl

variable (hJ hg hK hsrf) in
/-- **Journal Theorem 3.36, heat-flow correspondence, evolving case, over an arbitrary interval
of times.** Let `g_t` be smooth on every compact slab of the order-connected set `J`, with
`∂ₜg ≥ -2 Ric` at interior times, let `K` satisfy the evolving heat-kernel contract on every
compact slab of `J`, and let `J` have no least element (for example `(a, b]` with `g` not
extending to `a`, or `(-∞, 0]`). A family `v` of functions on `M` is the restriction to `J` of a
heat flow on the evolving metric flow over `J` if and only if `v` solves `∂_t v = Δ_{g_t} v`
classically on every closed interval `[c, d] ⊆ J`. -/
theorem exists_heatFlow_evolvingMetricFlowOfSuperRicciFlowOn_iff
    (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t) (v : ℝ → M → ℝ) :
    (∃ u : (𝓕).HeatFlow, ∀ t : J, u.value t = v t) ↔
      ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
        IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily g) v := by
  constructor
  · rintro ⟨u, hu⟩ c hc d hd hcd
    obtain ⟨s, hs, hsc⟩ := hJl c hc
    exact isHeatOn_heatFlow_evolvingMetricFlowOfSuperRicciFlowOn u ⟨s, hs⟩ hsc hcd hd
      fun t ht => (hu ⟨t, ht⟩).symm
  · intro h
    exact ⟨evolvingIntervalHeatFlowOfIsHeat hJ hg hK hsrf v h, fun t => rfl⟩

end Heat

section Conjugate

/-- **The density formula over `J`.** For a conjugate heat flow `μ` on the evolving metric flow
over `J` and `s < t` in `J`, `μ_s = V dg_s` with `V(y) = ∫ K(x, t; y, s) dμ_t(x)`. The slab
`[s, t]` is used. -/
theorem conjugateHeatFlow_evolvingMetricFlowOfSuperRicciFlowOn_eq_withDensity
    (ν : (𝓕).ConjugateHeatFlow) {s t : J} (hst : s < t) :
    evolvingIntervalConjugateMeasure ν s = (sliceVolume g s).withDensity
      (fun y => ENNReal.ofReal
        (conjugateKernelDensity K (evolvingIntervalConjugateMeasure ν t) t s y)) := by
  have hst' : (s : ℝ) ≤ t := hst.le
  let ν' : (evolvingSlabFlowOn hJ hg hK hsrf s.2 t.2 hst' Subset.rfl).ConjugateHeatFlow :=
    ν.restrict (𝓕) (hJ.out s.2 t.2)
  exact evolvingConjugateHeatFlow_eq_withDensity (hK s s.2 t t.2 hst') ν'
    (s := ⟨s, left_mem_Icc.mpr hst'⟩) (t := ⟨t, right_mem_Icc.mpr hst'⟩) hst

/-- The density at time `σ` of a conjugate heat flow over `J`, computed from a chosen later time
of `J` (zero at times outside `J` or without a later time). It does not depend on the later time
(`evolvingIntervalConjugateDensity_eq`). -/
def evolvingIntervalConjugateDensity (ν : (𝓕).ConjugateHeatFlow) : ℝ → M → ℝ := fun σ y =>
  open Classical in
  if h : σ ∈ J ∧ ∃ t ∈ J, σ < t then
    conjugateKernelDensity K
      (evolvingIntervalConjugateMeasure ν ⟨h.2.choose, h.2.choose_spec.1⟩) h.2.choose σ y
  else 0

/-- `evolvingIntervalConjugateDensity` is the backward density from any later time. Two later
times `t`, `t'` are compared on the slab `[s, max t t']`. -/
theorem evolvingIntervalConjugateDensity_eq (ν : (𝓕).ConjugateHeatFlow) {s t : J} (hst : s < t) :
    evolvingIntervalConjugateDensity ν s =
      conjugateKernelDensity K (evolvingIntervalConjugateMeasure ν t) t s := by
  have hex : (s : ℝ) ∈ J ∧ ∃ t' ∈ J, (s : ℝ) < t' := ⟨s.2, t, t.2, hst⟩
  set t' : J := ⟨hex.2.choose, hex.2.choose_spec.1⟩ with ht'
  have hst' : s < t' := Subtype.mk_lt_mk.mpr hex.2.choose_spec.2
  have hdef : evolvingIntervalConjugateDensity ν s =
      conjugateKernelDensity K (evolvingIntervalConjugateMeasure ν t') t' s := by
    funext y
    simp only [evolvingIntervalConjugateDensity, hex]
    rfl
  rw [hdef]
  obtain ⟨m, hmJ, htm, ht'm⟩ : ∃ m ∈ J, (t : ℝ) ≤ m ∧ (t' : ℝ) ≤ m := by
    rcases le_total (t : ℝ) t' with h | h
    exacts [⟨t', t'.2, h, le_rfl⟩, ⟨t, t.2, le_rfl, h⟩]
  have hsm : (s : ℝ) ≤ m := (Subtype.coe_lt_coe.mpr hst).le.trans htm
  let ν' : (evolvingSlabFlowOn hJ hg hK hsrf s.2 hmJ hsm Subset.rfl).ConjugateHeatFlow :=
    ν.restrict (𝓕) (hJ.out s.2 hmJ)
  have h₁ := evolvingConjugateDensity_eq (hK s s.2 m hmJ hsm) ν'
    (s := ⟨s, left_mem_Icc.mpr hsm⟩) (t := ⟨t, (Subtype.coe_lt_coe.mpr hst).le, htm⟩) hst
  have h₂ := evolvingConjugateDensity_eq (hK s s.2 m hmJ hsm) ν'
    (s := ⟨s, left_mem_Icc.mpr hsm⟩)
    (t := ⟨t', (Subtype.coe_lt_coe.mpr hst').le, ht'm⟩) hst'
  exact h₂.symm.trans h₁

/-- **The densities solve the conjugate heat equation.** For a conjugate heat flow `μ` on the
evolving metric flow over `J`, and `c ≤ d` in `J` below some `t ∈ J`, the densities `v_σ` of
`μ_σ` satisfy `-∂_σ v = Δ_{g_σ} v + (1/2) tr_{g_σ}(∂_σ g_σ) v` classically on `[c, d]`. The slab
`[c, t]` is used. -/
theorem isConjugateHeatOn_evolvingIntervalConjugateDensity (ν : (𝓕).ConjugateHeatFlow)
    {c d : ℝ} (hc : c ∈ J) (hd : d ∈ J) (hcd : c ≤ d) (t : J) (hdt : d < t) :
    IsConjugateHeatOn g c d (evolvingIntervalConjugateDensity ν) := by
  have hct : c ≤ t := hcd.trans hdt.le
  refine (isConjugateHeatOn_conjugateKernelDensity (hK c hc t t.2 hct)
    (evolvingIntervalConjugateMeasure ν t) le_rfl hdt le_rfl).congr fun r hr => ?_
  have hrJ : r ∈ J := hJ.out hc hd hr
  exact (evolvingIntervalConjugateDensity_eq ν (s := ⟨r, hrJ⟩)
    (Subtype.mk_lt_mk.mpr (hr.2.trans_lt hdt))).symm

variable (hJ hg hK hsrf) in
/-- **Conjugate heat solutions give conjugate heat flows over `J`.** Let `μ_t`, `t ∈ J`, be
probability measures with `μ_t = v_t dg_t` for a nonnegative `v` solving the conjugate heat
equation classically on `[s, t]` whenever `s ≤ t` in `J`. Then `μ` is a conjugate heat flow on the
evolving metric flow over `J`. Each pair of times uses the slab `[s, t]`. -/
def evolvingIntervalConjugateHeatFlowOfDensity (μ : J → ProbabilityMeasure M) (v : ℝ → M → ℝ)
    (hv0 : ∀ t ∈ J, ∀ x, 0 ≤ v t x)
    (hμ : ∀ t : J, (μ t : Measure M) =
      (sliceVolume g t).withDensity (fun x => ENNReal.ofReal (v t x)))
    (hv : ∀ s ∈ J, ∀ t ∈ J, s ≤ t → IsConjugateHeatOn g s t v) :
    (𝓕).ConjugateHeatFlow where
  probability t := μ t
  reproduction s t hst := by
    change (μ s : Measure M) = timeKernel (sliceVolume g) K s t ∘ₘ (μ t : Measure M)
    rcases hst.lt_or_eq with hlt | heq
    · rw [hμ s, hμ t]
      exact (timeKernel_comp_withDensity_of_isConjugateHeatOn (hK s s.2 t t.2 hst) hst
        (hg s s.2 t t.2 hst) le_rfl (Subtype.coe_lt_coe.mpr hlt) le_rfl (hv s s.2 t t.2 hst)
        (hv0 s s.2) (hv0 t t.2)).symm
    · subst heq
      rw [timeKernel_self, Measure.id_comp]

variable (hJ hg hK hsrf) in
/-- **Journal Theorem 3.36, conjugate-heat-flow correspondence, evolving case, over an arbitrary
interval of times.** Let `g_t` be smooth on every compact slab of the order-connected set `J`,
with `∂ₜg ≥ -2 Ric` at interior times, let `K` satisfy the evolving heat-kernel contract on every
compact slab of `J`, and let `J` have no greatest element (for example `[a, b)` with `g` not
extending to `b`, or `[0, ∞)`). A family of probability measures `μ_t`, `t ∈ J`, is a conjugate
heat flow on the evolving metric flow over `J` if and only if `μ_t = v_t dg_t` for a nonnegative
`v` solving the conjugate heat equation `-∂_t v = Δ_{g_t} v + (1/2) tr_{g_t}(∂_t g_t) v`
classically on every closed interval `[c, d] ⊆ J`. -/
theorem exists_conjugateHeatFlow_evolvingMetricFlowOfSuperRicciFlowOn_iff
    (hJr : ∀ s ∈ J, ∃ t ∈ J, s < t) (μ : J → ProbabilityMeasure M) :
    (∃ ν : (𝓕).ConjugateHeatFlow, ∀ t, evolvingIntervalConjugateMeasure ν t = μ t) ↔
      ∃ v : ℝ → M → ℝ, (∀ t ∈ J, ∀ x, 0 ≤ v t x) ∧
        (∀ t : J, (μ t : Measure M) =
          (sliceVolume g t).withDensity (fun x => ENNReal.ofReal (v t x))) ∧
        ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsConjugateHeatOn g c d v := by
  constructor
  · rintro ⟨ν, hν⟩
    refine ⟨evolvingIntervalConjugateDensity ν, fun t ht x => ?_, fun t => ?_,
      fun c hc d hd hcd => ?_⟩
    · obtain ⟨t', ht', htt'⟩ := hJr t ht
      rw [evolvingIntervalConjugateDensity_eq ν (s := ⟨t, ht⟩) (t := ⟨t', ht'⟩) htt']
      exact conjugateKernelDensity_nonneg (hK t ht t' ht' htt'.le) _ le_rfl htt' le_rfl x
    · obtain ⟨t', ht', htt'⟩ := hJr t t.2
      rw [← hν t, evolvingIntervalConjugateDensity_eq ν (s := t) (t := ⟨t', ht'⟩) htt']
      exact conjugateHeatFlow_evolvingMetricFlowOfSuperRicciFlowOn_eq_withDensity ν (s := t)
        (t := ⟨t', ht'⟩) htt'
    · obtain ⟨t', ht', hdt'⟩ := hJr d hd
      exact isConjugateHeatOn_evolvingIntervalConjugateDensity ν hc hd hcd ⟨t', ht'⟩ hdt'
  · rintro ⟨v, hv0, hμ, hv⟩
    exact ⟨evolvingIntervalConjugateHeatFlowOfDensity hJ hg hK hsrf μ v hv0 hμ hv,
      fun t => rfl⟩

end Conjugate

end Bamler.SmoothFlow

end
