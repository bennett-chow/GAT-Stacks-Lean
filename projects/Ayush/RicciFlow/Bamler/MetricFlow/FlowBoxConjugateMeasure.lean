/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FlowBoxLocalRep
import RicciFlow.Bamler.MetricFlow.SliceMeasurableEmbedding
import RicciFlow.Bamler.Spacetime.SliceTransition
import RicciFlow.Geometry.Measure.ComapWithDensityLocal

/-!
# Conjugate heat flows on the regular part have one density at all times

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.2,
Definition 9.11 (5) and Theorem 9.12(d). Lane FB-8 (measure layer) of the flow-box plan (scout
S-FLOWBOX) toward the named hypothesis `UnscathedChartRealizationK`.

Let `μ` be a conjugate heat flow on the metric flow `𝒳` over an interval `J ⊆ I`. Theorem 9.12(d)
says that on the regular part `R`, `μ_t = v_t dg_t` for a function `v` solving the conjugate heat
equation. As for the heat kernel (`regularPartHeatKernel`, module `RegularPartHeatKernel`), `dg_t`
is read chart-wise, and `v` is the function `regularPartConjugateDensity` on space-time: at a
regular point `z` with `𝔱(z) ∈ J` it is the density, given by Definition 9.11 (5), of `μ` pulled
back by a chosen regular chart through `z`; elsewhere it is `0`. Unlike `regularPartHeatKernel`,
no left-openness of `I` is assumed: the slice maps are measurable embeddings at every chart time
(`RegularChart.measurableEmbedding_slice_of_sigmaCompact`), so the densities read in two charts
agree at every common time (`RegularChart.density_eq_of_slice_eq_of_sigmaCompact`).

The second half reads the density through a flow-box **pre-chart** `(M', T, g', σ)` that is
locally a regular chart through a time-independent local isometry (`FlowBoxLocalRep`). There the
identity `σ_t^* μ_t = v(t, σ_t(·)) dg'_t` holds at **every** time `t` of a right-open interval
`J ⊆ T`, including a left end of `J`: it is proved near every point by pulling back the identity of
the representing chart, and glued over a countable cover of the σ-compact manifold `M'`
(`RicciFlow.Geometry.Measure.eq_withDensity_of_forall_mem_nhds_restrict_eq`). This is the measure
identity of Definition 9.11 (5) for the flow box.

## Main definitions

- `RegularChart.chartConjugateDensity φ hJI hJc μ`: the density of `μ` in the regular chart `φ`,
  chosen from `RegularChart.exists_conjugateDensity`.
- `regularPartConjugateDensity hJI hJc μ`: the density `v` of `μ` on the regular part (journal
  Theorem 9.12(d)), a function on space-time.

## Main results

- `RegularChart.density_eq_of_slice_eq_of_sigmaCompact`: chart independence of densities at every
  common chart time (no left-accumulation hypothesis).
- `regularPartConjugateDensity_toSpaceTime_eq`: **the chart identity**: every regular chart `ψ`
  reads `regularPartConjugateDensity` as its own density at the times of `J ∩ openTimes ψ` (when
  `J` is right-open; `regularPartConjugateDensity_toSpaceTime_eq_of_lt` needs only a later time
  of `J`).
- `comap_eq_withDensity_regularPartConjugateDensity`,
  `continuous_regularPartConjugateDensity_toSpaceTime`, `regularPartConjugateDensity_nonneg`:
  **journal Theorem 9.12(d)**: in every regular chart `ψ`, `ψ_s^* μ_s = v(ψ_s(·)) dg'_s` with a
  continuous chart representation, and `v ≥ 0`.
- `isConjugateHeatOn_regularPartConjugateDensity`: the chart representation of `v` solves the
  conjugate heat equation of `g'` on every `[c', d'] ⊆ J ∩ openTimes ψ` with a later time of
  `J ∩ openTimes ψ`.
- `continuous_of_flowBoxLocalRep`, `measurableEmbedding_of_flowBoxLocalRep`: the slice maps of a
  locally represented pre-chart are continuous, and measurable embeddings when injective.
- `comap_eq_withDensity_flowBoxRead`: **Definition 9.11 (5), measure identity, for a pre-chart**:
  `σ_t^* μ_t = v(t, σ_t(·)) dg'_t` at every time `t` of a right-open interval `J ⊆ T`.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

attribute [local instance] borelOf

namespace RegularChart

/-- **Chart independence of densities on a regular slice, at every chart time.** Let `s` be a
time of the chart intervals of two regular charts `φ`, `ψ`, with `φ(p, s) = ψ(q, s)`, and let `μ`
be a measure on `X_s` with continuous nonnegative densities `v`, `w` in the two charts:
`φ_s^* μ = v dg'_{φ,s}` and `ψ_s^* μ = w dg'_{ψ,s}`. Then `v(p) = w(q)`. Unlike
`RegularChart.density_eq_of_slice_eq`, `s` need not be a left-accumulation time of `I`. -/
theorem density_eq_of_slice_eq_of_sigmaCompact (φ ψ : F.RegularChart) {s : ℝ}
    (hsφ : s ∈ φ.times) (hsψ : s ∈ ψ.times) (μ : Measure (F.Slice ⟨s, φ.times_subset hsφ⟩))
    {v : φ.Carrier → ℝ} {w : ψ.Carrier → ℝ} (hv : Continuous v) (hw : Continuous w)
    (hv0 : ∀ y, 0 ≤ v y) (hw0 : ∀ y, 0 ≤ w y)
    (hvμ : Measure.comap (φ.slice ⟨s, hsφ⟩) μ =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)).withDensity
        fun y => ENNReal.ofReal (v y))
    (hwμ : Measure.comap (ψ.slice ⟨s, hsψ⟩) μ =
      (riemannianVolumeMeasure (𝓡 ψ.dim) ψ.Carrier (ψ.metric s)).withDensity
        fun y => ENNReal.ofReal (w y))
    {p : φ.Carrier} {q : ψ.Carrier}
    (hpq : φ.toSpaceTime (p, ⟨s, hsφ⟩) = ψ.toSpaceTime (q, ⟨s, hsψ⟩)) : v p = w q := by
  obtain ⟨-, χ, U, hU, hpU, hχp, hχ, hdiff, hiso⟩ :=
    exists_sliceTransition_isometry φ ψ hsφ hsψ hpq
  have hslice : ∀ a ∈ U, ψ.slice ⟨s, hsψ⟩ (χ a) = φ.slice ⟨s, hsφ⟩ a := by
    intro a ha
    have h := hχ a ha
    simp only [toSpaceTime, SpaceTime.mk.injEq, heq_eq_eq, true_and] at h
    exact h.symm
  have key := RicciFlow.Geometry.Measure.eqOn_density_of_isLocalDiffeomorphOn
    (φ.metric s) (ψ.metric s) hU hdiff hiso μ (φ.measurableEmbedding_slice_of_sigmaCompact hsφ)
    (ψ.measurableEmbedding_slice_of_sigmaCompact hsψ) hslice (ENNReal.continuous_ofReal.comp hv)
    (ENNReal.continuous_ofReal.comp hw) hvμ hwμ hpU
  simp only [Function.comp_apply, hχp] at key
  exact (ENNReal.ofReal_eq_ofReal_iff (hv0 p) (hw0 q)).1 key

section ChartDensity

variable (φ : F.RegularChart) {J : Set ℝ} (hJI : J ⊆ I) (hJc : J.OrdConnected)
  (μ : (F.restrict hJI).ConjugateHeatFlow)

/-- **The density of a conjugate heat flow in a regular chart** (Definition 9.11 (5), through
`RegularChart.exists_conjugateDensity`): `v ≥ 0` with `φ_t^* μ_t = v_t dg'_t` at every time `t` of
`J ∩ I'` with a later time of `J ∩ I'`, solving the conjugate heat equation of `g'`. -/
def chartConjugateDensity : ℝ → φ.Carrier → ℝ :=
  Classical.choose (φ.exists_conjugateDensity hJI hJc μ)

variable {φ}

/-- The chart density is nonnegative at the times of `J ∩ I'` with a later time of `J ∩ I'`. -/
theorem chartConjugateDensity_nonneg {t : ℝ} (ht : t ∈ J) (ht' : t ∈ φ.times)
    (hr : ∃ r, r ∈ J ∧ r ∈ φ.times ∧ t < r) (y : φ.Carrier) :
    0 ≤ φ.chartConjugateDensity hJI hJc μ t y :=
  (Classical.choose_spec (φ.exists_conjugateDensity hJI hJc μ)).1 t ht ht' hr y

/-- The chart density is a density of `φ_t^* μ_t` at the times of `J ∩ I'` with a later time of
`J ∩ I'`. -/
theorem comap_eq_withDensity_chartConjugateDensity {t : ℝ} (ht : t ∈ J) (ht' : t ∈ φ.times)
    (hr : ∃ r, r ∈ J ∧ r ∈ φ.times ∧ t < r) :
    Measure.comap (φ.slice ⟨t, ht'⟩) (μ.probability ⟨t, ht⟩).toMeasure =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)).withDensity
        fun y => ENNReal.ofReal (φ.chartConjugateDensity hJI hJc μ t y) :=
  (Classical.choose_spec (φ.exists_conjugateDensity hJI hJc μ)).2.1 t ht ht' hr

/-- The chart density solves the conjugate heat equation of `g'` on every `[c, d] ⊆ J ∩ I'` with
a later time of `J ∩ I'`. -/
theorem isConjugateHeatOn_chartConjugateDensity {c d : ℝ} (hc : c ∈ J) (hc' : c ∈ φ.times)
    (hd : d ∈ J) (hd' : d ∈ φ.times) (hr : ∃ r, r ∈ J ∧ r ∈ φ.times ∧ d < r) (hcd : c ≤ d) :
    IsConjugateHeatOn φ.metric c d (φ.chartConjugateDensity hJI hJc μ) :=
  (Classical.choose_spec (φ.exists_conjugateDensity hJI hJc μ)).2.2 c d hc hc' hd hd' hr hcd

/-- Each time slice of the chart density is continuous (indeed smooth) at the times of `J ∩ I'`
with a later time of `J ∩ I'`. -/
theorem continuous_chartConjugateDensity {t : ℝ} (ht : t ∈ J) (ht' : t ∈ φ.times)
    (hr : ∃ r, r ∈ J ∧ r ∈ φ.times ∧ t < r) :
    Continuous (φ.chartConjugateDensity hJI hJc μ t) :=
  ((φ.isConjugateHeatOn_chartConjugateDensity hJI hJc μ ht ht' ht ht' hr le_rfl).sliceSmooth t
    ⟨le_rfl, le_rfl⟩).continuous

end ChartDensity

end RegularChart

section RegularPartDensity

variable {J : Set ℝ} (hJI : J ⊆ I) (hJc : J.OrdConnected) (μ : (F.restrict hJI).ConjugateHeatFlow)

/-- **Journal Theorem 9.12(d): the density of a conjugate heat flow on the regular part.** At a
regular point `z` with `𝔱(z) ∈ J`: the chart density of `μ` (`RegularChart.chartConjugateDensity`)
at `z`, read in a chosen regular chart `φ` witnessing `z ∈ R` (Definition 9.11),
`φ(p, 𝔱(z)) = z`. Elsewhere `0`. The choice of the chart does not matter
(`regularPartConjugateDensity_toSpaceTime_eq`). -/
def regularPartConjugateDensity (z : F.SpaceTime) : ℝ :=
  open scoped Classical in
  if h : F.IsRegularPoint z ∧ (z.time : ℝ) ∈ J then
    (Classical.choose h.1).chartConjugateDensity hJI hJc μ
      (Classical.choose (Classical.choose_spec h.1).2).2
      (Classical.choose (Classical.choose_spec h.1).2).1
  else 0

/-- Outside the domain `{z ∈ R, 𝔱(z) ∈ J}` the density is `0`. -/
theorem regularPartConjugateDensity_of_not_mem {z : F.SpaceTime}
    (h : ¬ (z ∈ F.regularPart ∧ (z.time : ℝ) ∈ J)) : regularPartConjugateDensity hJI hJc μ z = 0 :=
  dite_eq_right h

/-- **The chart identity, with a later time.** For every regular chart `ψ`, every time
`s ∈ J ∩ openTimes ψ` before some time of `J`, and every `p`, the density `v(ψ(p, s))` is the
chart density of `ψ` at `(s, p)`. -/
theorem regularPartConjugateDensity_toSpaceTime_eq_of_lt (ψ : F.RegularChart) {s : ℝ}
    (hs : s ∈ ψ.openTimes) (hsJ : s ∈ J) {r : ℝ} (hrJ : r ∈ J) (hsr : s < r) (p : ψ.Carrier) :
    regularPartConjugateDensity hJI hJc μ (ψ.toSpaceTime (p, ⟨s, hs.1⟩)) =
      ψ.chartConjugateDensity hJI hJc μ s p := by
  set z := ψ.toSpaceTime (p, ⟨s, hs.1⟩) with hzdef
  have hzt : (z.time : ℝ) = s := rfl
  have h : F.IsRegularPoint z ∧ (z.time : ℝ) ∈ J := ⟨ψ.isRegularPoint (p, ⟨s, hs.1⟩) hs.2, hsJ⟩
  rw [regularPartConjugateDensity, dite_eq_left h]
  set χ := Classical.choose h.1 with hχdef
  have hχ := Classical.choose_spec h.1
  set q := Classical.choose hχ.2 with hqdef
  have hq : χ.toSpaceTime q = z := Classical.choose_spec hχ.2
  have hq2 : (q.2 : ℝ) = s := (congrArg (fun w : F.SpaceTime => (w.time : ℝ)) hq).trans hzt
  have hsχ : s ∈ χ.times := hq2 ▸ q.2.2
  obtain ⟨r₁, hr₁J, hr₁χ, hsr₁⟩ := exists_gt_mem_of_mem_nhdsWithin hJc hχ.1 hJI hsJ hrJ hsr
  obtain ⟨r₂, hr₂J, hr₂ψ, hsr₂⟩ := exists_gt_mem_of_mem_nhdsWithin hJc hs.2 hJI hsJ hrJ hsr
  have hlχ : ∃ r, r ∈ J ∧ r ∈ χ.times ∧ s < r := ⟨r₁, hr₁J, hr₁χ, hsr₁⟩
  have hlψ : ∃ r, r ∈ J ∧ r ∈ ψ.times ∧ s < r := ⟨r₂, hr₂J, hr₂ψ, hsr₂⟩
  have hq' : q = (q.1, ⟨s, hsχ⟩) := Prod.ext rfl (Subtype.ext hq2)
  have key := RegularChart.density_eq_of_slice_eq_of_sigmaCompact χ ψ hsχ hs.1
    (μ.probability ⟨s, hsJ⟩).toMeasure
    (χ.continuous_chartConjugateDensity hJI hJc μ hsJ hsχ hlχ)
    (ψ.continuous_chartConjugateDensity hJI hJc μ hsJ hs.1 hlψ)
    (χ.chartConjugateDensity_nonneg hJI hJc μ hsJ hsχ hlχ)
    (ψ.chartConjugateDensity_nonneg hJI hJc μ hsJ hs.1 hlψ)
    (χ.comap_eq_withDensity_chartConjugateDensity hJI hJc μ hsJ hsχ hlχ)
    (ψ.comap_eq_withDensity_chartConjugateDensity hJI hJc μ hsJ hs.1 hlψ)
    (p := q.1) (q := p) (by rw [← hq', hq])
  rw [← key]
  exact congrArg (fun r => χ.chartConjugateDensity hJI hJc μ r q.1) hq2

/-- **The chart identity** (the gluing statement of journal Theorem 9.12(d)). If `J` is
right-open, then for every regular chart `ψ`, every time `s ∈ J ∩ openTimes ψ` and every `p`, the
density `v(ψ(p, s))` is the chart density of `ψ` at `(s, p)`. -/
theorem regularPartConjugateDensity_toSpaceTime_eq (hJr : ∀ s ∈ J, ∃ t ∈ J, s < t)
    (ψ : F.RegularChart) {s : ℝ} (hs : s ∈ ψ.openTimes) (hsJ : s ∈ J) (p : ψ.Carrier) :
    regularPartConjugateDensity hJI hJc μ (ψ.toSpaceTime (p, ⟨s, hs.1⟩)) =
      ψ.chartConjugateDensity hJI hJc μ s p :=
  let ⟨_, hrJ, hsr⟩ := hJr s hsJ
  regularPartConjugateDensity_toSpaceTime_eq_of_lt hJI hJc μ ψ hs hsJ hrJ hsr p

/-- **Journal Theorem 9.12(d): `μ_s = v dg_s` on `R_s`**, chart-wise. If `J` is right-open, then
for every regular chart `ψ` and every time `s ∈ J ∩ openTimes ψ`:
`ψ_s^* μ_s = v(ψ_s(·)) dg'_s`. -/
theorem comap_eq_withDensity_regularPartConjugateDensity (hJr : ∀ s ∈ J, ∃ t ∈ J, s < t)
    (ψ : F.RegularChart) {s : ℝ} (hs : s ∈ ψ.openTimes) (hsJ : s ∈ J) :
    Measure.comap (ψ.slice ⟨s, hs.1⟩) (μ.probability ⟨s, hsJ⟩).toMeasure =
      (riemannianVolumeMeasure (𝓡 ψ.dim) ψ.Carrier (ψ.metric s)).withDensity
        fun p => ENNReal.ofReal
          (regularPartConjugateDensity hJI hJc μ (ψ.toSpaceTime (p, ⟨s, hs.1⟩))) := by
  obtain ⟨r₀, hr₀J, hsr₀⟩ := hJr s hsJ
  obtain ⟨r, hrJ, hrψ, hsr⟩ := exists_gt_mem_of_mem_nhdsWithin hJc hs.2 hJI hsJ hr₀J hsr₀
  rw [ψ.comap_eq_withDensity_chartConjugateDensity hJI hJc μ hsJ hs.1 ⟨r, hrJ, hrψ, hsr⟩]
  congr 1
  funext p
  rw [regularPartConjugateDensity_toSpaceTime_eq hJI hJc μ hJr ψ hs hsJ p]

/-- **The chart representation of the density is continuous** on every time slice
`s ∈ J ∩ openTimes ψ`, if `J` is right-open. -/
theorem continuous_regularPartConjugateDensity_toSpaceTime (hJr : ∀ s ∈ J, ∃ t ∈ J, s < t)
    (ψ : F.RegularChart) {s : ℝ} (hs : s ∈ ψ.openTimes) (hsJ : s ∈ J) :
    Continuous fun p : ψ.Carrier =>
      regularPartConjugateDensity hJI hJc μ (ψ.toSpaceTime (p, ⟨s, hs.1⟩)) := by
  obtain ⟨r₀, hr₀J, hsr₀⟩ := hJr s hsJ
  obtain ⟨r, hrJ, hrψ, hsr⟩ := exists_gt_mem_of_mem_nhdsWithin hJc hs.2 hJI hsJ hr₀J hsr₀
  have heq : (fun p : ψ.Carrier =>
      regularPartConjugateDensity hJI hJc μ (ψ.toSpaceTime (p, ⟨s, hs.1⟩))) =
      ψ.chartConjugateDensity hJI hJc μ s :=
    funext fun p => regularPartConjugateDensity_toSpaceTime_eq hJI hJc μ hJr ψ hs hsJ p
  rw [heq]
  exact ψ.continuous_chartConjugateDensity hJI hJc μ hsJ hs.1 ⟨r, hrJ, hrψ, hsr⟩

/-- **The density is nonnegative** everywhere, if `J` is right-open (it is `0` off
`{z ∈ R, 𝔱(z) ∈ J}`). -/
theorem regularPartConjugateDensity_nonneg (hJr : ∀ s ∈ J, ∃ t ∈ J, s < t) (z : F.SpaceTime) :
    0 ≤ regularPartConjugateDensity hJI hJc μ z := by
  rw [regularPartConjugateDensity]
  split_ifs with h
  · have hχ := Classical.choose_spec h.1
    have hq := Classical.choose_spec hχ.2
    set χ := Classical.choose h.1
    set q := Classical.choose hχ.2
    have hq2 : (q.2 : ℝ) = z.time := congrArg (fun w : F.SpaceTime => (w.time : ℝ)) hq
    have hqJ : (q.2 : ℝ) ∈ J := hq2 ▸ h.2
    have hχq : χ.times ∈ 𝓝[I] (q.2 : ℝ) := by
      rw [hq2]
      exact hχ.1
    obtain ⟨r₀, hr₀J, hqr₀⟩ := hJr _ hqJ
    obtain ⟨r, hrJ, hrχ, hqr⟩ := exists_gt_mem_of_mem_nhdsWithin hJc hχq hJI hqJ hr₀J hqr₀
    exact χ.chartConjugateDensity_nonneg hJI hJc μ hqJ q.2.2 ⟨r, hrJ, hrχ, hqr⟩ q.1
  · exact le_rfl

open scoped Classical in
/-- **Journal Theorem 9.12(d): the density solves the conjugate heat equation**, chart-wise. For
every regular chart `ψ` and every `[c', d'] ⊆ J ∩ openTimes ψ` with a later time of
`J ∩ openTimes ψ`, the chart representation `(r, p) ↦ v(ψ(p, r))` (extended by `0` outside the
chart interval) solves the conjugate heat equation of `g'` classically on `[c', d']`. -/
theorem isConjugateHeatOn_regularPartConjugateDensity :
    ∀ (ψ : F.RegularChart) (c' d' : ℝ), c' ∈ J → c' ∈ ψ.openTimes → d' ∈ J → d' ∈ ψ.openTimes →
      (∃ r ∈ J, r ∈ ψ.openTimes ∧ d' < r) → c' ≤ d' →
      IsConjugateHeatOn ψ.metric c' d' (fun r p => if hr : r ∈ ψ.times then
        regularPartConjugateDensity hJI hJc μ (ψ.toSpaceTime (p, ⟨r, hr⟩)) else 0) := by
  intro ψ c' d' hc hc' hd hd' hr hcd
  obtain ⟨r, hrJ, hrψ, hdr⟩ := hr
  refine (ψ.isConjugateHeatOn_chartConjugateDensity hJI hJc μ hc hc'.1 hd hd'.1
    ⟨r, hrJ, hrψ.1, hdr⟩ hcd).congr fun t ht => ?_
  have htψ : t ∈ ψ.openTimes := ψ.ordConnected_openTimes.out hc' hd' ht
  have htJ : t ∈ J := hJc.out hc hd ht
  funext p
  simp only [dite_eq_left htψ.1]
  exact (regularPartConjugateDensity_toSpaceTime_eq_of_lt hJI hJc μ ψ htψ htJ hrJ
    (ht.2.trans_lt hdr) p).symm

end RegularPartDensity

section FlowBox

variable {n : ℕ} {M' : Type u} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M']
  [IsManifold (𝓡 n) ∞ M'] [T2Space M'] [SigmaCompactSpace M'] {T : Set ℝ} {hTI : T ⊆ I}
  {g' : ℝ → SmoothRiemannianMetric (𝓡 n) M'} {σ : ∀ r : T, M' → F.Slice ⟨r, hTI r.2⟩}

omit [T2Space M'] [SigmaCompactSpace M'] in
/-- **The slice maps of a locally represented pre-chart are continuous**: if near every point
`y` the pre-chart is a regular chart `ψ` read through a local diffeomorphism `θ` at the time `r`
(`FlowBoxLocalRep`), then `σ_r = ψ_r ∘ θ` near `y` is continuous. -/
theorem continuous_of_flowBoxLocalRep (r : T) (hrep : ∀ y : M', FlowBoxLocalRep hTI g' σ y r) :
    Continuous (σ r) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  obtain ⟨ψ, θ, U, J₀, hy₀, hJ₀, hR⟩ := hrep y₀
  have hr₀ : (r : ℝ) ∈ J₀ := mem_of_mem_nhdsWithin r.2 hJ₀
  have hrψ : (r : ℝ) ∈ ψ.times := (hR.subset_openTimes hr₀).1
  have heq : (fun y => ψ.slice ⟨r, hrψ⟩ (θ y)) =ᶠ[𝓝 y₀] σ r :=
    Filter.eventually_of_mem (hR.isOpen.mem_nhds hy₀) fun y hy =>
      (hR.slice_eq r.2 hrψ hr₀ hy).symm
  exact ((ψ.continuous_slice _).continuousAt.comp
    (hR.isLocalDiffeomorphOn ⟨y₀, hy₀⟩).contMDiffAt.continuousAt).congr heq

omit [T2Space M'] in
/-- **The slice maps of a locally represented pre-chart are measurable embeddings** when
injective (Borel structures; `M'` is σ-compact). -/
theorem measurableEmbedding_of_flowBoxLocalRep (r : T)
    (hrep : ∀ y : M', FlowBoxLocalRep hTI g' σ y r) (hσ : Function.Injective (σ r)) :
    MeasurableEmbedding (σ r) :=
  haveI := borelSpace_borelOf M'
  measurableEmbedding_of_continuous_of_injective_of_sigmaCompact
    (continuous_of_flowBoxLocalRep r hrep) hσ

/-- **Definition 9.11 (5), measure identity, for a flow-box pre-chart** (journal Theorem 9.12(d)
read through the pre-chart). Let the pre-chart `(M', T, g', σ)` be locally a regular chart at
every point and time (`FlowBoxLocalRep`), with injective slice maps, and let `μ` be a conjugate
heat flow over a right-open interval `J ⊆ T`. Then at **every** time `t ∈ J`, including a left
end of `J`, `σ_t^* μ_t = v(t, σ_t(·)) dg'_t` with `v = regularPartConjugateDensity`. -/
theorem comap_eq_withDensity_flowBoxRead (hrep : ∀ r ∈ T, ∀ y : M', FlowBoxLocalRep hTI g' σ y r)
    (hσ : ∀ r : T, Function.Injective (σ r)) {J : Set ℝ} (hJ : J ⊆ T) (hJc : J.OrdConnected)
    (hJr : ∀ s ∈ J, ∃ t ∈ J, s < t) (μ : (F.restrict (hJ.trans hTI)).ConjugateHeatFlow)
    {t : ℝ} (ht : t ∈ J) :
    Measure.comap (σ ⟨t, hJ ht⟩) (μ.probability ⟨t, ht⟩).toMeasure =
      (riemannianVolumeMeasure (𝓡 n) M' (g' t)).withDensity fun y => ENNReal.ofReal
        (regularPartConjugateDensity (hJ.trans hTI) hJc μ ⟨⟨t, hTI (hJ ht)⟩, σ ⟨t, hJ ht⟩ y⟩) := by
  have := borelSpace_borelOf M'
  have hemb := measurableEmbedding_of_flowBoxLocalRep ⟨t, hJ ht⟩ (hrep t (hJ ht))
    (hσ ⟨t, hJ ht⟩)
  refine RicciFlow.Geometry.Measure.eq_withDensity_of_forall_mem_nhds_restrict_eq fun y₀ => ?_
  obtain ⟨ψ, θ, U, J₀, hy₀, hJ₀, hR⟩ := hrep t (hJ ht) y₀
  have := borelSpace_borelOf ψ.Carrier
  have ht₀ : t ∈ J₀ := mem_of_mem_nhdsWithin (hJ ht) hJ₀
  have htψ : t ∈ ψ.openTimes := hR.subset_openTimes ht₀
  obtain ⟨S, hSU, hSo, hy₀S, hS⟩ :=
    RicciFlow.Geometry.Measure.exists_comap_restrict_eq_withDensity_of_isLocalDiffeomorphOn
      (g' t) (ψ.metric t) hR.isOpen hR.isLocalDiffeomorphOn (hR.inner_eq t ht₀)
      (μ.probability ⟨t, ht⟩).toMeasure hemb (ψ.measurableEmbedding_slice_of_sigmaCompact htψ.1)
      (fun x hx => (hR.slice_eq (hJ ht) htψ.1 ht₀ hx).symm)
      (ENNReal.continuous_ofReal.comp (continuous_regularPartConjugateDensity_toSpaceTime
        (hJ.trans hTI) hJc μ hJr ψ htψ ht)).measurable
      (comap_eq_withDensity_regularPartConjugateDensity (hJ.trans hTI) hJc μ hJr ψ htψ ht) hy₀
  refine ⟨S, hSo.mem_nhds hy₀S, hSo.measurableSet, hS.trans (withDensity_congr_ae ?_)⟩
  refine (ae_restrict_iff' hSo.measurableSet).2 (Eventually.of_forall fun y hy => ?_)
  exact congrArg (fun z => ENNReal.ofReal (regularPartConjugateDensity (hJ.trans hTI) hJc μ z))
    (hR.mk_slice_eq t (hJ ht) htψ.1 ht₀ y (hSU hy)).symm

end FlowBox

end Bamler.MetricFlow

end
