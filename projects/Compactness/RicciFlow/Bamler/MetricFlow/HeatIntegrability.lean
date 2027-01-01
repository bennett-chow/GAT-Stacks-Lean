/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatEquality

/-!
# Backward integrability and conserved pairing of heat flows

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023,
Proposition 3.15(d) (p. 1146); arXiv 2008.09298v2, label `Prop_properties_CHK`(d).

Printed statement: for a heat flow `u` and a conjugate heat flow `μ` over the same `I'`, if
`u_t` is `μ_t`-integrable for some `t`, then the same holds for all `t ∈ I'`, and
`∫ u_t dμ_t` is constant. The printed proof writes
`∫ u_{t₁} dμ_{t₁} = ∫∫ u_{t₁} dν_{x;t₁} dμ_{t₂}(x) = ∫ u_{t₂} dμ_{t₂}`. The first step is
Fubini and needs integrability at the earlier time `t₁`.

The forward direction (earlier integrability implies later integrability and equal integrals)
is `HeatFlow.integrable_forward` and `HeatFlow.integral_eq_of_integrable` in
`ForwardHeat.lean`. This file adds:

* `HeatFlow.integrable_iff_integrable_abs_heat`: the exact Tonelli criterion. For `s < t`,
  `u_s` is `μ_s`-integrable iff the heat evolution `x ↦ ∫ |u_s| dν_{x;s}` of `|u_s|` is
  `μ_t`-integrable. The `μ_s`-measurability of `u_s` is proved from rowwise
  integrability and mutual absolute continuity of the rows.
* `HeatFlow.lintegral_ofReal_eq_of_nonneg`: for nonnegative flows the extended pairing
  `∫⁻ u_t dμ_t ∈ [0, ∞]` is constant in time, with no integrability hypothesis.
* `HeatFlow.integrable_backward_of_ge` and `HeatFlow.integrable_backward_of_le`: backward
  integrability for flows bounded below (resp. above) at the earlier time.
* `HeatFlow.integrable_iff_of_nonneg` and `HeatFlow.integral_eq_of_nonneg` (and `nonpos`
  versions): the full statement of 3.15(d) for one-signed heat flows.

The unrestricted signed backward statement is false on an actual metric flow:
`HeatIntegrabilityCounterexample.lean`. The correct general statement is the Tonelli
criterion above: integrability at `t` of `u_t` is replaced by integrability at `t` of the heat
evolution of `|u_s|`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ}

/-- Before a later time, a conjugate heat flow is absolutely continuous with respect to every
transition row. -/
theorem ConjugateHeatFlow.absolutelyContinuous_kernel (F : MetricFlow.{u} I)
    (μ : F.ConjugateHeatFlow) (s t : I) (hst : s < t) (x : F.Slice t) :
    (μ.probability s : Measure (F.Slice s)) ≪ F.kernel s t hst.le x := by
  rw [μ.reproduction s t hst.le]
  exact Measure.absolutelyContinuous_comp_of_forall_rows _ _
    (fun y => F.kernel_absolutelyContinuous s t hst y x)

/-- A conjugate heat flow has a point at every time. -/
theorem ConjugateHeatFlow.nonempty_slice (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow)
    (t : I) : Nonempty (F.Slice t) := by
  obtain ⟨x, -⟩ := (Eventually.of_forall (fun _ => True.intro) :
    ∀ᵐ _ ∂(μ.probability t : Measure (F.Slice t)), True).exists
  exact ⟨x⟩

/-- Before a later time, every heat-flow slice is almost everywhere strongly measurable for
the conjugate measure. -/
theorem HeatFlow.aestronglyMeasurable_conjugate (F : MetricFlow.{u} I) (u : F.HeatFlow)
    (μ : F.ConjugateHeatFlow) (s t : I) (hst : s < t) :
    AEStronglyMeasurable (u.value s) (μ.probability s : Measure (F.Slice s)) := by
  obtain ⟨x⟩ := μ.nonempty_slice F t
  exact (u.integrable s t hst.le x).aestronglyMeasurable.mono_ac
    (μ.absolutelyContinuous_kernel F s t hst x)

/-- The heat evolution of `|u_s|` is almost everywhere strongly measurable for a later
conjugate measure. -/
theorem HeatFlow.aestronglyMeasurable_abs_heat (F : MetricFlow.{u} I) (u : F.HeatFlow)
    (μ : F.ConjugateHeatFlow) (s t : I) (hst : s < t) :
    AEStronglyMeasurable (fun x => ∫ y, |u.value s y| ∂F.kernel s t hst.le x)
      (μ.probability t : Measure (F.Slice t)) := by
  have h := u.aestronglyMeasurable_conjugate F μ s t hst
  rw [μ.reproduction s t hst.le, Measure.comp_eq_comp_const_apply] at h
  simpa only [Real.norm_eq_abs, Kernel.const_apply] using h.norm.integral_kernel_comp

/-- Exact Tonelli criterion: for `s < t`, the earlier slice of a heat flow is integrable for the
earlier conjugate measure iff the heat evolution of its absolute value is integrable for the
later conjugate measure. -/
theorem HeatFlow.integrable_iff_integrable_abs_heat (F : MetricFlow.{u} I) (u : F.HeatFlow)
    (μ : F.ConjugateHeatFlow) (s t : I) (hst : s < t) :
    Integrable (u.value s) (μ.probability s : Measure (F.Slice s)) ↔
      Integrable (fun x => ∫ y, |u.value s y| ∂F.kernel s t hst.le x)
        (μ.probability t : Measure (F.Slice t)) := by
  have hm := u.aestronglyMeasurable_conjugate F μ s t hst
  rw [μ.reproduction s t hst.le] at hm ⊢
  rw [Measure.integrable_comp_iff hm]
  simp only [Real.norm_eq_abs]
  exact ⟨fun h => h.2, fun h => ⟨ae_of_all _ (u.integrable s t hst.le), h⟩⟩

/-- For a nonnegative earlier slice, the extended pairing with conjugate heat flows is
conserved, in `[0, ∞]`, with no integrability hypothesis. -/
theorem HeatFlow.lintegral_ofReal_eq_of_nonneg (F : MetricFlow.{u} I) (u : F.HeatFlow)
    (μ : F.ConjugateHeatFlow) (s t : I) (hst : s ≤ t) (h : ∀ y, 0 ≤ u.value s y) :
    (∫⁻ x, ENNReal.ofReal (u.value t x) ∂(μ.probability t : Measure (F.Slice t))) =
      ∫⁻ y, ENNReal.ofReal (u.value s y) ∂(μ.probability s : Measure (F.Slice s)) := by
  rcases eq_or_lt_of_le hst with heq | hlt
  · subst heq
    rfl
  have hm := (u.aestronglyMeasurable_conjugate F μ s t hlt).aemeasurable.ennreal_ofReal
  rw [μ.reproduction s t hst] at hm ⊢
  rw [Measure.lintegral_bind (F.kernel s t hst).aemeasurable hm]
  refine lintegral_congr fun x => ?_
  rw [u.reproduction s t hst x, ofReal_integral_eq_lintegral_ofReal (u.integrable s t hst x)
    (ae_of_all _ h)]

/-- Backward integrability for a heat flow bounded below at the earlier time. -/
theorem HeatFlow.integrable_backward_of_ge (F : MetricFlow.{u} I) (u : F.HeatFlow)
    (μ : F.ConjugateHeatFlow) (s t : I) (hst : s ≤ t) {c : ℝ}
    (hc : ∀ y, c ≤ u.value s y)
    (hi : Integrable (u.value t) (μ.probability t : Measure (F.Slice t))) :
    Integrable (u.value s) (μ.probability s : Measure (F.Slice s)) := by
  rcases eq_or_lt_of_le hst with heq | hlt
  · subst heq
    exact hi
  rw [u.integrable_iff_integrable_abs_heat F μ s t hlt]
  refine Integrable.mono' (hi.add (integrable_const (2 * max (-c) 0)))
    (u.aestronglyMeasurable_abs_heat F μ s t hlt) (ae_of_all _ fun x => ?_)
  have hint := u.integrable s t hlt.le x
  have hbound : ∀ y, |u.value s y| ≤ u.value s y + 2 * max (-c) 0 := fun y => by
    have := hc y
    rcases le_total 0 (u.value s y) with h0 | h0
    · rw [abs_of_nonneg h0]
      linarith [le_max_right (-c) 0]
    · rw [abs_of_nonpos h0]
      linarith [le_max_left (-c) 0]
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y => abs_nonneg _)]
  calc (∫ y, |u.value s y| ∂F.kernel s t hlt.le x)
      ≤ ∫ y, (u.value s y + 2 * max (-c) 0) ∂F.kernel s t hlt.le x :=
        integral_mono hint.abs (hint.add (integrable_const _)) hbound
    _ = u.value t x + 2 * max (-c) 0 := by
        rw [integral_add hint (integrable_const _), ← u.reproduction s t hlt.le x]
        simp

/-- Backward integrability for a heat flow bounded above at the earlier time. -/
theorem HeatFlow.integrable_backward_of_le (F : MetricFlow.{u} I) (u : F.HeatFlow)
    (μ : F.ConjugateHeatFlow) (s t : I) (hst : s ≤ t) {c : ℝ}
    (hc : ∀ y, u.value s y ≤ c)
    (hi : Integrable (u.value t) (μ.probability t : Measure (F.Slice t))) :
    Integrable (u.value s) (μ.probability s : Measure (F.Slice s)) := by
  have hfun : ∀ r, (u.neg F).value r = -u.value r := fun _ => rfl
  have h := (u.neg F).integrable_backward_of_ge F μ s t hst (c := -c)
    (fun y => by simpa using hc y) (by rw [hfun]; exact hi.neg)
  rw [hfun] at h
  simpa only [neg_neg] using h.neg

/-- For a heat flow bounded below at the earlier time, integrability at the earlier and the
later time are equivalent. -/
theorem HeatFlow.integrable_iff_of_ge (F : MetricFlow.{u} I) (u : F.HeatFlow)
    (μ : F.ConjugateHeatFlow) (s t : I) (hst : s ≤ t) {c : ℝ} (hc : ∀ y, c ≤ u.value s y) :
    Integrable (u.value s) (μ.probability s : Measure (F.Slice s)) ↔
      Integrable (u.value t) (μ.probability t : Measure (F.Slice t)) :=
  ⟨u.integrable_forward F μ s t hst, u.integrable_backward_of_ge F μ s t hst hc⟩

/-- For a heat flow bounded above at the earlier time, integrability at the earlier and the
later time are equivalent. -/
theorem HeatFlow.integrable_iff_of_le (F : MetricFlow.{u} I) (u : F.HeatFlow)
    (μ : F.ConjugateHeatFlow) (s t : I) (hst : s ≤ t) {c : ℝ} (hc : ∀ y, u.value s y ≤ c) :
    Integrable (u.value s) (μ.probability s : Measure (F.Slice s)) ↔
      Integrable (u.value t) (μ.probability t : Measure (F.Slice t)) :=
  ⟨u.integrable_forward F μ s t hst, u.integrable_backward_of_le F μ s t hst hc⟩

/-- For a heat flow bounded below at the earlier time, later integrability gives the conserved
pairing. -/
theorem HeatFlow.integral_eq_of_ge (F : MetricFlow.{u} I) (u : F.HeatFlow)
    (μ : F.ConjugateHeatFlow) (s t : I) (hst : s ≤ t) {c : ℝ} (hc : ∀ y, c ≤ u.value s y)
    (hi : Integrable (u.value t) (μ.probability t : Measure (F.Slice t))) :
    (∫ x, u.value t x ∂(μ.probability t : Measure (F.Slice t))) =
      ∫ y, u.value s y ∂(μ.probability s : Measure (F.Slice s)) :=
  u.integral_eq_of_integrable F μ s t hst (u.integrable_backward_of_ge F μ s t hst hc hi)

/-- For a heat flow bounded above at the earlier time, later integrability gives the conserved
pairing. -/
theorem HeatFlow.integral_eq_of_le (F : MetricFlow.{u} I) (u : F.HeatFlow)
    (μ : F.ConjugateHeatFlow) (s t : I) (hst : s ≤ t) {c : ℝ} (hc : ∀ y, u.value s y ≤ c)
    (hi : Integrable (u.value t) (μ.probability t : Measure (F.Slice t))) :
    (∫ x, u.value t x ∂(μ.probability t : Measure (F.Slice t))) =
      ∫ y, u.value s y ∂(μ.probability s : Measure (F.Slice s)) :=
  u.integral_eq_of_integrable F μ s t hst (u.integrable_backward_of_le F μ s t hst hc hi)

/-- Journal Proposition 3.15(d) for nonnegative heat flows: integrability at any one time is
equivalent to integrability at any other time. -/
theorem HeatFlow.integrable_iff_of_nonneg (F : MetricFlow.{u} I) (u : F.HeatFlow)
    (μ : F.ConjugateHeatFlow) (hu : ∀ t y, 0 ≤ u.value t y) (s t : I) :
    Integrable (u.value s) (μ.probability s : Measure (F.Slice s)) ↔
      Integrable (u.value t) (μ.probability t : Measure (F.Slice t)) := by
  rcases le_total s t with hst | hts
  · exact u.integrable_iff_of_ge F μ s t hst (hu s)
  · exact (u.integrable_iff_of_ge F μ t s hts (hu t)).symm

/-- Journal Proposition 3.15(d) for nonnegative heat flows: under integrability at one time,
the pairing with a conjugate heat flow is the same at every time. -/
theorem HeatFlow.integral_eq_of_nonneg (F : MetricFlow.{u} I) (u : F.HeatFlow)
    (μ : F.ConjugateHeatFlow) (hu : ∀ t y, 0 ≤ u.value t y) (s t : I)
    (hi : Integrable (u.value s) (μ.probability s : Measure (F.Slice s))) :
    (∫ x, u.value t x ∂(μ.probability t : Measure (F.Slice t))) =
      ∫ y, u.value s y ∂(μ.probability s : Measure (F.Slice s)) := by
  rcases le_total s t with hst | hts
  · exact u.integral_eq_of_integrable F μ s t hst hi
  · exact (u.integral_eq_of_ge F μ t s hts (hu t) hi).symm

/-- Journal Proposition 3.15(d) for nonpositive heat flows: integrability at any one time is
equivalent to integrability at any other time. -/
theorem HeatFlow.integrable_iff_of_nonpos (F : MetricFlow.{u} I) (u : F.HeatFlow)
    (μ : F.ConjugateHeatFlow) (hu : ∀ t y, u.value t y ≤ 0) (s t : I) :
    Integrable (u.value s) (μ.probability s : Measure (F.Slice s)) ↔
      Integrable (u.value t) (μ.probability t : Measure (F.Slice t)) := by
  rcases le_total s t with hst | hts
  · exact u.integrable_iff_of_le F μ s t hst (hu s)
  · exact (u.integrable_iff_of_le F μ t s hts (hu t)).symm

/-- Journal Proposition 3.15(d) for nonpositive heat flows: under integrability at one time,
the pairing with a conjugate heat flow is the same at every time. -/
theorem HeatFlow.integral_eq_of_nonpos (F : MetricFlow.{u} I) (u : F.HeatFlow)
    (μ : F.ConjugateHeatFlow) (hu : ∀ t y, u.value t y ≤ 0) (s t : I)
    (hi : Integrable (u.value s) (μ.probability s : Measure (F.Slice s))) :
    (∫ x, u.value t x ∂(μ.probability t : Measure (F.Slice t))) =
      ∫ y, u.value s y ∂(μ.probability s : Measure (F.Slice s)) := by
  rcases le_total s t with hst | hts
  · exact u.integral_eq_of_integrable F μ s t hst hi
  · exact (u.integral_eq_of_le F μ t s hts (hu t) hi).symm

end Bamler.MetricFlow
