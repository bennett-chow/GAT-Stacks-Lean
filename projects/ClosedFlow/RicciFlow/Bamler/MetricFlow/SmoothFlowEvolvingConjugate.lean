/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothFlowEvolvingHeat
import RicciFlow.Analysis.Heat.EvolvingHeatPDEConjugate

/-!
# Conjugate heat flows on the evolving metric flow are conjugate heat solutions

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36,
second assertion, second half ("conjugate heat flows on `𝒳` correspond to measures of the form
`v dg_t`, where `v` is a solution to the conjugate heat equation"), for the metric flow
`evolvingFlowOn hab hg hK hsrf hJ` of a smooth super Ricci flow `g_t` on `[a, b]` over a compact
connected boundaryless manifold, restricted to times `J ⊆ [a, b]`. The conjugate heat equation of
the source (3.10) is `-∂_t v = Δ_{g_t} v + (1/2) tr_{g_t}(∂_t g_t) v`; its classical solutions on
`[c, d]` are `IsConjugateHeatOn g c d v`.

As for the first assertion, the only analytic hypothesis is the evolving heat-kernel contract
`IsEvolvingHeatKernel g a b K` (heat-kernel existence, unproved here). The smoothness of the flow
(`MetricFamilySmoothOn`), already a hypothesis of the flow, enters the converse direction through
the first variation of the volume.

Main results:
- `evolvingConjugateHeatFlow_eq_withDensity`: for a conjugate heat flow `μ` and `s < t` in `J`,
  `μ_s = V dg_s` with `V(y) = ∫ K(x, t; y, s) dμ_t(x)`.
- `isConjugateHeatOn_evolvingConjugateDensity`: these densities (independent of `t`) solve the
  conjugate heat equation on every `[c, d] ⊆ J` below a later time of `J`.
- `evolvingConjugateHeatFlowOfDensity`: conversely, nonnegative densities `v_t` of probability
  measures solving the conjugate heat equation give a conjugate heat flow (duality with the heat
  equation, Green's second identity and the first variation of the volume).
- `exists_evolvingConjugateHeatFlow_iff`: **the correspondence**, when `J` is order-connected
  without greatest element (for example `[a, b)`).

At a greatest time `t₀ ∈ J` the measure of a conjugate heat flow is an arbitrary probability
measure (for example a point mass), so the correspondence is stated for `J` without a greatest
element; the general statement before `t₀` is `evolvingConjugateHeatFlow_eq_withDensity`.
-/

open Set Filter Function MeasureTheory ProbabilityTheory
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature (RealTimeInterval MetricFamilySmoothOn)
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

/-- The measure of a conjugate heat flow on the evolving metric flow at time `t`, as a measure
on the manifold. -/
abbrev evolvingConjugateMeasure {hab : a ≤ b}
    {hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g}
    {hK : IsEvolvingHeatKernel g a b K} {hsrf : IsSuperRicciFlowOn g (Ioo a b)} {J : Set ℝ}
    {hJ : J ⊆ Icc a b} (μ : (evolvingFlowOn hab hg hK hsrf hJ).ConjugateHeatFlow) (t : J) :
    Measure M :=
  (μ.probability t : Measure ((evolvingFlowOn hab hg hK hsrf hJ).Slice t))

variable {hab : a ≤ b} {hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g}
  (hK : IsEvolvingHeatKernel g a b K) {hsrf : IsSuperRicciFlowOn g (Ioo a b)} {J : Set ℝ}
  {hJ : J ⊆ Icc a b}

omit [ConnectedSpace M] in
/-- The measures of a conjugate heat flow are probability measures on the manifold. -/
instance isProbabilityMeasure_evolvingConjugateMeasure
    (μ : (evolvingFlowOn hab hg hK hsrf hJ).ConjugateHeatFlow) (t : J) :
    IsProbabilityMeasure (evolvingConjugateMeasure μ t) :=
  (μ.probability t).2

include hK in
omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] in
/-- The backward evolution of a finite measure is continuous at an earlier time. -/
private theorem continuous_conjugateKernelDensity (μ : Measure M) [IsFiniteMeasure μ]
    {s t : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    Continuous (conjugateKernelDensity K μ t s) :=
  ((isConjugateHeatOn_conjugateKernelDensity hK μ has hst htb).sliceSmooth s
    (left_mem_Icc.mpr le_rfl)).continuous

/-- **The density formula.** For a conjugate heat flow `μ` on the evolving metric flow and
`s < t` in `J`, `μ_s = V dg_s` with `V(y) = ∫ K(x, t; y, s) dμ_t(x)`. -/
theorem evolvingConjugateHeatFlow_eq_withDensity
    (μ : (evolvingFlowOn hab hg hK hsrf hJ).ConjugateHeatFlow) {s t : J} (hst : s < t) :
    evolvingConjugateMeasure μ s = (sliceVolume g s).withDensity
      (fun y => ENNReal.ofReal
        (conjugateKernelDensity K (evolvingConjugateMeasure μ t) t s y)) := by
  have h := μ.reproduction s t hst.le
  change evolvingConjugateMeasure μ s =
    timeKernel (sliceVolume g) K s t ∘ₘ evolvingConjugateMeasure μ t at h
  rw [h]
  exact timeKernel_comp_eq_withDensity_conjugateKernelDensity hK (hJ s.2).1
    (Subtype.coe_lt_coe.mpr hst) (hJ t.2).2 _

/-- The density at time `σ` of a conjugate heat flow, computed from a chosen later time of `J`
(zero at times outside `J` or without a later time). It does not depend on the later time
(`evolvingConjugateDensity_eq`). -/
def evolvingConjugateDensity (μ : (evolvingFlowOn hab hg hK hsrf hJ).ConjugateHeatFlow) :
    ℝ → M → ℝ := fun σ y =>
  open Classical in
  if h : σ ∈ J ∧ ∃ t ∈ J, σ < t then
    conjugateKernelDensity K (evolvingConjugateMeasure μ ⟨h.2.choose, h.2.choose_spec.1⟩)
      h.2.choose σ y
  else 0

/-- `evolvingConjugateDensity` is the backward density from any later time. -/
theorem evolvingConjugateDensity_eq (μ : (evolvingFlowOn hab hg hK hsrf hJ).ConjugateHeatFlow)
    {s t : J} (hst : s < t) :
    evolvingConjugateDensity hK μ s =
      conjugateKernelDensity K (evolvingConjugateMeasure μ t) t s := by
  have hex : (s : ℝ) ∈ J ∧ ∃ t' ∈ J, (s : ℝ) < t' := ⟨s.2, t, t.2, hst⟩
  set t' : J := ⟨hex.2.choose, hex.2.choose_spec.1⟩ with ht'
  have hst' : s < t' := Subtype.mk_lt_mk.mpr hex.2.choose_spec.2
  have hdef : evolvingConjugateDensity hK μ s =
      conjugateKernelDensity K (evolvingConjugateMeasure μ t') t' s := by
    funext y
    simp only [evolvingConjugateDensity, hex]
    rfl
  rw [hdef]
  have has : a ≤ (s : ℝ) := (hJ s.2).1
  have h₁ := evolvingConjugateHeatFlow_eq_withDensity hK μ hst'
  have h₂ := evolvingConjugateHeatFlow_eq_withDensity hK μ hst
  exact eq_of_withDensity_ofReal_eq (g s)
    (continuous_conjugateKernelDensity hK _ has (Subtype.coe_lt_coe.mpr hst') (hJ t'.2).2)
    (continuous_conjugateKernelDensity hK _ has (Subtype.coe_lt_coe.mpr hst) (hJ t.2).2)
    (conjugateKernelDensity_nonneg hK _ has (Subtype.coe_lt_coe.mpr hst') (hJ t'.2).2)
    (conjugateKernelDensity_nonneg hK _ has (Subtype.coe_lt_coe.mpr hst) (hJ t.2).2)
    (h₁.symm.trans h₂)

/-- **The densities solve the conjugate heat equation.** For a conjugate heat flow `μ` on the
evolving metric flow over an order-connected `J`, and `c ≤ d` in `J` below some `t ∈ J`, the
densities `v_σ` of `μ_σ` satisfy `-∂_σ v = Δ_{g_σ} v + (1/2) tr_{g_σ}(∂_σ g_σ) v` classically on
`[c, d]`. -/
theorem isConjugateHeatOn_evolvingConjugateDensity (hJc : J.OrdConnected)
    (μ : (evolvingFlowOn hab hg hK hsrf hJ).ConjugateHeatFlow) {c d : ℝ} (hc : c ∈ J)
    (hd : d ∈ J) (t : J) (hdt : d < t) :
    IsConjugateHeatOn g c d (evolvingConjugateDensity hK μ) := by
  refine (isConjugateHeatOn_conjugateKernelDensity hK (evolvingConjugateMeasure μ t)
    (hJ hc).1 hdt (hJ t.2).2).congr fun r hr => ?_
  have hrJ : r ∈ J := hJc.out hc hd hr
  exact (evolvingConjugateDensity_eq hK μ (s := ⟨r, hrJ⟩)
    (Subtype.mk_lt_mk.mpr (hr.2.trans_lt hdt))).symm

/-- **Conjugate heat solutions give conjugate heat flows.** Let `μ_t`, `t ∈ J`, be probability
measures with `μ_t = v_t dg_t` for a nonnegative `v` solving the conjugate heat equation
classically on `[s, t]` whenever `s ≤ t` in `J`. Then `μ` is a conjugate heat flow on the
evolving metric flow. -/
def evolvingConjugateHeatFlowOfDensity (μ : J → ProbabilityMeasure M) (v : ℝ → M → ℝ)
    (hv0 : ∀ t ∈ J, ∀ x, 0 ≤ v t x)
    (hμ : ∀ t : J, (μ t : Measure M) =
      (sliceVolume g t).withDensity (fun x => ENNReal.ofReal (v t x)))
    (hv : ∀ s ∈ J, ∀ t ∈ J, s ≤ t → IsConjugateHeatOn g s t v) :
    (evolvingFlowOn hab hg hK hsrf hJ).ConjugateHeatFlow where
  probability t := μ t
  reproduction s t hst := by
    change (μ s : Measure M) = timeKernel (sliceVolume g) K s t ∘ₘ (μ t : Measure M)
    rcases hst.lt_or_eq with hlt | heq
    · rw [hμ s, hμ t]
      exact (timeKernel_comp_withDensity_of_isConjugateHeatOn hK hab hg (hJ s.2).1
        (Subtype.coe_lt_coe.mpr hlt) (hJ t.2).2 (hv s s.2 t t.2 hst) (hv0 s s.2)
        (hv0 t t.2)).symm
    · subst heq
      rw [timeKernel_self, Measure.id_comp]

/-- **Journal Theorem 3.36, conjugate-heat-flow correspondence, evolving case.** Let `g_t` be a
smooth super Ricci flow on `[a, b]` whose heat kernel `K` satisfies the evolving heat-kernel
contract, and let `J ⊆ [a, b]` be order-connected with no greatest element (for example
`[a, b)`). A family of probability measures `μ_t`, `t ∈ J`, is a conjugate heat flow on the
evolving metric flow if and only if `μ_t = v_t dg_t` for a nonnegative `v` solving the conjugate
heat equation `-∂_t v = Δ_{g_t} v + (1/2) tr_{g_t}(∂_t g_t) v` classically on every closed
interval `[c, d] ⊆ J`. -/
theorem exists_evolvingConjugateHeatFlow_iff (hJr : ∀ s ∈ J, ∃ t ∈ J, s < t)
    (hJc : J.OrdConnected) (μ : J → ProbabilityMeasure M) :
    (∃ ν : (evolvingFlowOn hab hg hK hsrf hJ).ConjugateHeatFlow,
        ∀ t, evolvingConjugateMeasure ν t = μ t) ↔
      ∃ v : ℝ → M → ℝ, (∀ t ∈ J, ∀ x, 0 ≤ v t x) ∧
        (∀ t : J, (μ t : Measure M) =
          (sliceVolume g t).withDensity (fun x => ENNReal.ofReal (v t x))) ∧
        ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsConjugateHeatOn g c d v := by
  constructor
  · rintro ⟨ν, hν⟩
    refine ⟨evolvingConjugateDensity hK ν, fun t ht x => ?_, fun t => ?_,
      fun c hc d hd _ => ?_⟩
    · obtain ⟨t', ht', htt'⟩ := hJr t ht
      rw [evolvingConjugateDensity_eq hK ν (s := ⟨t, ht⟩) (t := ⟨t', ht'⟩) htt']
      exact conjugateKernelDensity_nonneg hK _ (hJ ht).1 htt' (hJ ht').2 x
    · obtain ⟨t', ht', htt'⟩ := hJr t t.2
      rw [← hν t, evolvingConjugateDensity_eq hK ν (s := t) (t := ⟨t', ht'⟩) htt']
      exact evolvingConjugateHeatFlow_eq_withDensity hK ν (s := t) (t := ⟨t', ht'⟩) htt'
    · obtain ⟨t', ht', hdt'⟩ := hJr d hd
      exact isConjugateHeatOn_evolvingConjugateDensity hK hJc ν hc hd ⟨t', ht'⟩ hdt'
  · rintro ⟨v, hv0, hμ, hv⟩
    exact ⟨evolvingConjugateHeatFlowOfDensity hK μ v hv0 hμ hv, fun t => rfl⟩

end Bamler.SmoothFlow

end
