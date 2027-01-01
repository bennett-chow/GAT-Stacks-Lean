/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothFlowStaticHeat
import RicciFlow.Analysis.Heat.StaticHeatPDEConjugate

/-!
# Conjugate heat flows on the static metric flow are conjugate heat solutions

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36,
second assertion, second half ("conjugate heat flows on `𝒳` correspond to measures of the form
`v dg_t`, where `v` is a solution to the conjugate heat equation"), for the static metric flow
`ricciNonnegStaticMetricFlow g hg J` of a metric with `Ric ≥ 0` on a compact connected
boundaryless manifold. For a static metric the conjugate heat equation of the source is
`-∂_t v = Δ_g v` (its trace term `½ tr(∂_t g) v` vanishes). It is stated as: `r ↦ v(-r)` is a
classical solution of the heat equation.

Main results:
- `conjugateHeatFlow_eq_withDensity`: for a conjugate heat flow `μ` and `s < t` in `J`,
  `μ_s = V dg` with `V(y) = ∫ H_g(t - s, x, y) dμ_t(x)`.
- `isHeatOnStationary_conjugateHeatFlow_density`: these densities solve the conjugate heat
  equation on every `[a, b]` with `b < t`.
- `conjugateHeatFlowOfDensity`: conversely, nonnegative densities `v_t` of probability measures
  solving the conjugate heat equation give a conjugate heat flow.
- `exists_conjugateHeatFlow_iff`: **the correspondence**. If `J` is order-connected with no
  greatest element, a family of probability measures `μ_t` is a conjugate heat flow if and only
  if `μ_t = v_t dg` for a nonnegative `v` with `r ↦ v(-r)` a classical solution of the heat
  equation on every closed interval of `-J`.

At a greatest time `t₀ ∈ J` the measure `μ_{t₀}` of a conjugate heat flow is an arbitrary
probability measure (for example a point mass), so the correspondence is stated for `J` without
a greatest element; the general statement before `t₀` is `conjugateHeatFlow_eq_withDensity`.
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

/-- The measure of a conjugate heat flow at time `t`, as a measure on the manifold. -/
abbrev conjugateMeasure (μ : (ricciNonnegStaticMetricFlow g hg J).ConjugateHeatFlow) (t : J) :
    Measure M :=
  (μ.probability t : Measure ((ricciNonnegStaticMetricFlow g hg J).Slice t))

/-- The measures of a conjugate heat flow are probability measures on the manifold. -/
instance isProbabilityMeasure_conjugateMeasure
    (μ : (ricciNonnegStaticMetricFlow g hg J).ConjugateHeatFlow) (t : J) :
    IsProbabilityMeasure (conjugateMeasure g hg μ t) :=
  (μ.probability t).2

/-- **The density formula.** For a conjugate heat flow `μ` on the static metric flow and
`s < t` in `J`, `μ_s = V dg` with `V(y) = ∫ H_g(t - s, x, y) dμ_t(x)`. -/
theorem conjugateHeatFlow_eq_withDensity
    (μ : (ricciNonnegStaticMetricFlow g hg J).ConjugateHeatFlow) {s t : J} (hst : s < t) :
    conjugateMeasure g hg μ s = (riemannianVolumeMeasure I M g).withDensity
      (fun y => ENNReal.ofReal
        (measureHeatDensity g (conjugateMeasure g hg μ t) ((t : ℝ) - s) y)) := by
  have h := μ.reproduction s t hst.le
  change conjugateMeasure g hg μ s = staticHeatKernel g s t ∘ₘ conjugateMeasure g hg μ t at h
  rw [h]
  exact staticHeatKernel_comp_eq_withDensity g (Subtype.coe_lt_coe.mpr hst) _

/-- **The densities solve the conjugate heat equation.** For a conjugate heat flow `μ` and
`t ∈ J`, the densities `v_σ = V(t - σ, ·)` of `μ_σ` (`σ < t`) satisfy `-∂_σ v = Δ_g v`: the
function `r ↦ v_{-r}` is a classical solution of the heat equation on every `[-b, -a]` with
`a ≤ b < t`. -/
theorem isHeatOnStationary_conjugateHeatFlow_density
    (μ : (ricciNonnegStaticMetricFlow g hg J).ConjugateHeatFlow) (t : J) {a b : ℝ}
    (hab : a ≤ b) (hbt : b < t) :
    IsHeatOnStationary (RealTimeInterval.closed (-b) (-a) (neg_le_neg hab)) g
      (fun r => measureHeatDensity g (conjugateMeasure g hg μ t) ((t : ℝ) - -r)) := by
  have hV := isHeatOnStationary_measureHeatDensity g (conjugateMeasure g hg μ t)
    (sub_pos.mpr hbt) (sub_le_sub_left hab (t : ℝ))
  have h := isHeatOnStationary_closed_comp_add g _ hV (a' := -b) (b' := -a) (c := t)
    (by ring) (by ring) (neg_le_neg hab)
  refine isHeatOnStationary_congr_closed h fun r _ => ?_
  rw [sub_neg_eq_add, add_comm]

/-- The density at time `σ` of a conjugate heat flow, computed from a chosen later time of `J`
(zero at times outside `J` or without a later time). It does not depend on the later time
(`conjugateDensity_eq`). -/
def conjugateDensity (μ : (ricciNonnegStaticMetricFlow g hg J).ConjugateHeatFlow) :
    ℝ → M → ℝ := fun σ y =>
  open Classical in
  if h : σ ∈ J ∧ ∃ t ∈ J, σ < t then
    measureHeatDensity g (conjugateMeasure g hg μ ⟨h.2.choose, h.2.choose_spec.1⟩)
      (h.2.choose - σ) y
  else 0

/-- `conjugateDensity` is the density from any later time. -/
theorem conjugateDensity_eq (μ : (ricciNonnegStaticMetricFlow g hg J).ConjugateHeatFlow)
    {s t : J} (hst : s < t) :
    conjugateDensity g hg μ s = measureHeatDensity g (conjugateMeasure g hg μ t) ((t : ℝ) - s) := by
  have hex : (s : ℝ) ∈ J ∧ ∃ t' ∈ J, (s : ℝ) < t' := ⟨s.2, t, t.2, hst⟩
  set t' : J := ⟨hex.2.choose, hex.2.choose_spec.1⟩ with ht'
  have hst' : s < t' := Subtype.mk_lt_mk.mpr hex.2.choose_spec.2
  have hdef : conjugateDensity g hg μ s =
      measureHeatDensity g (conjugateMeasure g hg μ t') ((t' : ℝ) - s) := by
    funext y
    simp only [conjugateDensity, hex]
    rfl
  rw [hdef]
  have h₁ := conjugateHeatFlow_eq_withDensity g hg μ hst'
  have h₂ := conjugateHeatFlow_eq_withDensity g hg μ hst
  exact eq_of_withDensity_ofReal_eq g
    (continuous_measureHeatDensity g _ (sub_pos.mpr (Subtype.coe_lt_coe.mpr hst')))
    (continuous_measureHeatDensity g _ (sub_pos.mpr (Subtype.coe_lt_coe.mpr hst)))
    (measureHeatDensity_nonneg g _ (sub_pos.mpr (Subtype.coe_lt_coe.mpr hst')))
    (measureHeatDensity_nonneg g _ (sub_pos.mpr (Subtype.coe_lt_coe.mpr hst)))
    (h₁.symm.trans h₂)

/-- **Conjugate heat solutions give conjugate heat flows.** Let `μ_t`, `t ∈ J`, be probability
measures with `μ_t = v_t dg` for a nonnegative `v` such that `r ↦ v(-r)` is a classical solution
of the heat equation on `[-t, -s]` whenever `s ≤ t` in `J`. Then `μ` is a conjugate heat flow on
the static metric flow. -/
def conjugateHeatFlowOfDensity (μ : J → ProbabilityMeasure M) (v : ℝ → M → ℝ)
    (hv0 : ∀ t ∈ J, ∀ x, 0 ≤ v t x)
    (hμ : ∀ t : J, (μ t : Measure M) =
      (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (v t x)))
    (hv : ∀ s ∈ J, ∀ t ∈ J, ∀ hst : s ≤ t,
      IsHeatOnStationary (RealTimeInterval.closed (-t) (-s) (neg_le_neg hst)) g
        (fun r => v (-r))) :
    (ricciNonnegStaticMetricFlow g hg J).ConjugateHeatFlow where
  probability t := μ t
  reproduction s t hst := by
    change (μ s : Measure M) = staticHeatKernel g s t ∘ₘ (μ t : Measure M)
    rcases hst.lt_or_eq with hlt | heq
    · have hlt' : (s : ℝ) < t := Subtype.coe_lt_coe.mpr hlt
      have hW := hv s s.2 t t.2 hst
      have hvt : Continuous (v t) := by
        have h := hW.sliceSmooth (-t) (left_mem_Icc.mpr (neg_le_neg hst))
        simpa only [neg_neg] using h.continuous
      rw [staticHeatKernel_comp_eq_withDensity g hlt', hμ s]
      congr 1
      funext y
      congr 1
      rw [hμ t, show (t : ℝ) - s = -s - -t by ring,
        measureHeatDensity_withDensity_eq_integral g hvt (hv0 t t.2) (neg_lt_neg hlt') y]
      have h := eq_integral_staticHeatKernel_of_isHeatOnStationary g (neg_le_neg hst) hW y
      simp only [neg_neg] at h
      exact h
    · subst heq
      rw [staticHeatKernel_self, Measure.id_comp]

/-- **Journal Theorem 3.36, conjugate-heat-flow correspondence, static case.** Let `J` be
order-connected with no greatest element (for example a right-open interval). A family of
probability measures `μ_t`, `t ∈ J`, is a conjugate heat flow on the static metric flow if and
only if `μ_t = v_t dg` for a nonnegative `v` solving the conjugate heat equation
`-∂_t v = Δ_g v`, i.e. `r ↦ v(-r)` is a classical solution of the heat equation on `[-b, -a]`
for all `a ≤ b` in `J`. -/
theorem exists_conjugateHeatFlow_iff (hJ : ∀ s ∈ J, ∃ t ∈ J, s < t) (hJc : J.OrdConnected)
    (μ : J → ProbabilityMeasure M) :
    (∃ ν : (ricciNonnegStaticMetricFlow g hg J).ConjugateHeatFlow,
        ∀ t, conjugateMeasure g hg ν t = μ t) ↔
      ∃ v : ℝ → M → ℝ, (∀ t ∈ J, ∀ x, 0 ≤ v t x) ∧
        (∀ t : J, (μ t : Measure M) =
          (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (v t x))) ∧
        ∀ a ∈ J, ∀ b ∈ J, ∀ hab : a ≤ b,
          IsHeatOnStationary (RealTimeInterval.closed (-b) (-a) (neg_le_neg hab)) g
            (fun r => v (-r)) := by
  constructor
  · rintro ⟨ν, hν⟩
    refine ⟨conjugateDensity g hg ν, fun t ht x => ?_, fun t => ?_, fun a ha b hb hab => ?_⟩
    · obtain ⟨t', ht', htt'⟩ := hJ t ht
      rw [conjugateDensity_eq g hg ν (s := ⟨t, ht⟩) (t := ⟨t', ht'⟩) htt']
      exact measureHeatDensity_nonneg g _ (sub_pos.mpr htt') x
    · obtain ⟨t', ht', htt'⟩ := hJ t t.2
      rw [← hν t, conjugateDensity_eq g hg ν (s := t) (t := ⟨t', ht'⟩) htt']
      exact conjugateHeatFlow_eq_withDensity g hg ν (s := t) (t := ⟨t', ht'⟩) htt'
    · obtain ⟨t', ht', hbt'⟩ := hJ b hb
      refine isHeatOnStationary_congr_closed
        (isHeatOnStationary_conjugateHeatFlow_density g hg ν ⟨t', ht'⟩ hab hbt')
        fun r hr => ?_
      have hrJ : -r ∈ J := hJc.out ha hb ⟨le_neg.mpr hr.2, neg_le.mpr hr.1⟩
      have hlt : (⟨-r, hrJ⟩ : J) < ⟨t', ht'⟩ :=
        Subtype.mk_lt_mk.mpr ((neg_le.mpr hr.1).trans_lt hbt')
      exact (conjugateDensity_eq g hg ν hlt).symm
  · rintro ⟨v, hv0, hμ, hv⟩
    exact ⟨conjugateHeatFlowOfDensity g hg μ v hv0 hμ
      (fun s hs t ht hst => hv s hs t ht hst), fun t => rfl⟩

end Bamler.SmoothFlow

end
