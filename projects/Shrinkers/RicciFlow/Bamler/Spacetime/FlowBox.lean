/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.SliceTopology

/-!
# The flow-box representation of survival maps

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.1,
Definitions 9.1, 9.3 and 9.5. Lane FB-2 of the flow-box plan (scout S-FLOWBOX) toward the named
hypothesis `UnscathedChartRealizationK` (`Bamler.MetricFlow.ChartRealization`): near a point of a
time slice, the survival maps `y ↦ y(r)` are read in one atlas chart, `y(r) = φ(θ y, r)`, with
`θ` continuous (a local diffeomorphism when read in a chart at the initial time).

Everything is stated for an abstract Ricci flow spacetime `𝓢 : RicciFlowSpacetime I 𝓜`. The only
compatibility used is the pairwise compatibility of the atlas charts (a field of
`RicciFlowSpacetime`): through the uniqueness of worldlines, and in the chart form through the
compatibility maps themselves. For the regular part of a metric flow it is the hypothesis
`hcompat`.

## Main results

- `times_subset_survivalTimes`, `survivalPoint_eq_chart_of_mem_times`: if `x(s) = φ(c, s)` for an
  atlas chart `φ`, then `x` survives until every time `r` of the chart interval, with
  `x(r) = φ(c, r)` (the worldline of `x` continues along the chart line).
- `exists_chartSlice_survival_near`: through every point of `𝓜_t` passes an atlas chart slice,
  open in `𝓜_t`, whose points survive on `(t - ε, t + ε) ∩ I`.
- `eq_of_survivalPoint_eq`: survival maps are injective.
- `exists_flowBoxRep_chart` (FB-2, chart form): if `x₀ = φ₀(c₀, t)` survives on an interval
  `J ∋ t`, then for every `s₀ ∈ J` and every atlas chart `φ` through `x₀(s₀)` there are an open
  `V ∋ c₀` and an injective local diffeomorphism `θ` on `V` such that every `φ₀(c, t)`, `c ∈ V`,
  survives on `φ.times` with `φ₀(c, t)(r) = φ(θ c, r)`.
- `exists_flowBoxRep_of_mem_range`, `exists_flowBoxRep` (FB-2, slice form): the same on an open
  subset `S` of `𝓜_t`, with `θ` continuous on an open neighbourhood `U ⊆ S` of `y₀`.
- `continuousOn_survivalPoint`, `isOpen_setOf_mem_survivalTimes`: the survival map to time `s`
  is continuous on the points of `𝓜_t` that survive until `s`, and these form an open subset.
- `continuousOn_survivalPoint_prod`: the flow map `(y, s) ↦ y(s)` is jointly continuous on its
  domain `{(y, s) : y ∈ 𝓜_t, s ∈ I'_y}`.
- `dim_eq_of_survivalPoint_mem_range`: atlas charts through two points of one worldline have the
  same dimension (via `dim_eq_of_isLocalDiffeomorphAt`: a local diffeomorphism between manifolds
  modelled on `ℝᵐ` and `ℝⁿ` forces `m = n`).
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace RicciFlow.Geometry

/-- **A local diffeomorphism between manifolds modelled on `ℝᵐ` and `ℝⁿ` forces `m = n`**: its
differential at the point is a linear isomorphism `ℝᵐ ≃ ℝⁿ`. -/
theorem dim_eq_of_isLocalDiffeomorphAt {m n : ℕ} {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {f : M → N} {x : M}
    (h : IsLocalDiffeomorphAt (𝓡 m) (𝓡 n) ∞ f x) : m = n := by
  have h' := (h.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.finrank_eq
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) =
    Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) at h'
  simpa only [finrank_euclideanSpace_fin] using h'

namespace RicciFlowSpacetime

universe u

variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] {𝓢 : RicciFlowSpacetime I 𝓜}

section ChartSurvival

/-- **A chart value of the survival map certifies survival**: if `x(r) = φ(c, r)` for a product
chart `φ` and a chart time `r`, then `x` survives until `r` (otherwise `x(r)` is the junk value
`x`, of time `t(x) ≠ r`). -/
theorem mem_survivalTimes_of_survivalPoint_eq_chart {φ : SpacetimeChart I 𝓜 𝓢.time} {x : 𝓜}
    {c : φ.Carrier} {r : ℝ} (hr : r ∈ φ.times) (h : 𝓢.survivalPoint x r = φ (c, ⟨r, hr⟩)) :
    r ∈ 𝓢.survivalTimes x := by
  by_contra hn
  have hx : 𝓢.survivalPoint x r = x := by
    unfold survivalPoint
    rw [dite_eq_right hn]
  have htx : 𝓢.time x = r := by rw [← hx, h, time_chart_apply]
  exact hn (htx ▸ 𝓢.time_mem_survivalTimes x)

/-- **Survival extends along a chart line** (survival extension; R-FB01 A1). If `x(s) = φ(c, s)`
for an atlas chart `φ`, then `x` survives until every time of the chart interval. The worldline
of `x` on the segment between `t(x)` and `s` is glued to the chart line `r ↦ φ(c, r)`: near a time
of `φ.times` the glued curve is the chart line (chart intervals are relatively open, and on the
segment the two agree by `survivalPoint_eq_chart`); near any other time of the segment between
`t(x)` and `r` it is the survival map of `x`. -/
theorem times_subset_survivalTimes {φ : SpacetimeChart I 𝓜 𝓢.time} (hφ : φ ∈ 𝓢.atlas) {x : 𝓜}
    {c : φ.Carrier} {s : ℝ} (hsφ : s ∈ φ.times) (hp : 𝓢.survivalPoint x s = φ (c, ⟨s, hsφ⟩)) :
    φ.times ⊆ 𝓢.survivalTimes x := by
  classical
  intro r hrφ
  have hs : s ∈ 𝓢.survivalTimes x := mem_survivalTimes_of_survivalPoint_eq_chart hsφ hp
  obtain ⟨cl, hcl⟩ := exists_chartLine φ c hsφ
  let γ : ℝ → 𝓜 := fun σ => if σ ∈ uIcc (𝓢.time x) s then 𝓢.survivalPoint x σ else cl σ
  have hsr : uIcc s r ⊆ φ.times := φ.ordConnected_times.uIcc_subset hsφ hrφ
  have hI : uIcc (𝓢.time x) r ⊆ I := 𝓢.ordConnected.uIcc_subset (𝓢.time_mem x) (φ.times_subset hrφ)
  have hγ : 𝓢.IsWorldlineOn γ (uIcc (𝓢.time x) r) := by
    intro σ hσ
    by_cases hσφ : σ ∈ φ.times
    · refine ⟨φ, hφ, c, ?_⟩
      filter_upwards [nhdsWithin_mono σ hI (φ.times_mem_nhdsWithin σ hσφ)] with ρ hρ
      refine ⟨hρ, ?_⟩
      by_cases hρs : ρ ∈ uIcc (𝓢.time x) s
      · simp only [γ, ite_eq_left hρs]
        exact survivalPoint_eq_chart hφ hs hsφ hp (mem_survivalTimes_of_mem_uIcc hs hρs) hρ
      · simp only [γ, ite_eq_right hρs]
        exact hcl ρ hρ
    · have hev : ∀ᶠ ρ in 𝓝[uIcc (𝓢.time x) r] σ, ρ ∈ uIcc (𝓢.time x) s := by
        have hσsr : σ ∉ uIcc s r := fun h => hσφ (hsr h)
        have hcl : IsClosed (uIcc s r) := isClosed_Icc
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hcl.isOpen_compl.mem_nhds hσsr),
          self_mem_nhdsWithin] with ρ hρ₁ hρ₂
        rcases uIcc_subset_uIcc_union_uIcc hρ₂ with h | h
        · exact h
        · exact absurd h hρ₁
      have hσs : σ ∈ uIcc (𝓢.time x) s := hev.self_of_nhdsWithin hσ
      obtain ⟨ψ, hψ, b, hb⟩ := 𝓢.isWorldlineOn_survivalPoint_survivalTimes x σ
        (mem_survivalTimes_of_mem_uIcc hs hσs)
      refine ⟨ψ, hψ, b, ?_⟩
      have hle : 𝓝[uIcc (𝓢.time x) r] σ ≤ 𝓝[𝓢.survivalTimes x] σ :=
        nhdsWithin_le_of_mem (hev.mono fun ρ hρ => mem_survivalTimes_of_mem_uIcc hs hρ)
      filter_upwards [hle hb, hev] with ρ ⟨hρψ, hρ⟩ hρs
      refine ⟨hρψ, ?_⟩
      simp only [γ, ite_eq_left hρs]
      exact hρ
  have hγx : γ (𝓢.time x) = x := by
    simp only [γ, ite_eq_left (left_mem_uIcc : 𝓢.time x ∈ uIcc (𝓢.time x) s)]
    exact 𝓢.survivalPoint_time x
  exact ⟨γ r, γ, hγ, hγx, rfl⟩

/-- **The survival map follows a chart line on the whole chart interval** (R-FB01 A2): if
`x(s) = φ(c, s)` for an atlas chart `φ`, then `x(r) = φ(c, r)` for every time `r` of the chart
interval (no survival hypothesis: survival follows, `times_subset_survivalTimes`). -/
theorem survivalPoint_eq_chart_of_mem_times {φ : SpacetimeChart I 𝓜 𝓢.time} (hφ : φ ∈ 𝓢.atlas)
    {x : 𝓜} {c : φ.Carrier} {s : ℝ} (hsφ : s ∈ φ.times)
    (hp : 𝓢.survivalPoint x s = φ (c, ⟨s, hsφ⟩)) {r : ℝ} (hrφ : r ∈ φ.times) :
    𝓢.survivalPoint x r = φ (c, ⟨r, hrφ⟩) :=
  survivalPoint_eq_chart hφ (mem_survivalTimes_of_survivalPoint_eq_chart hsφ hp) hsφ hp
    (times_subset_survivalTimes hφ hsφ hp hrφ) hrφ

/-- **Chart slices with uniform short-time survival** (the local step of
`exists_pos_forall_survival_near_of_isCompact`; R-FB01 A3): through every point `z` of `𝓜_t`
passes the slice of an atlas chart `φ` at time `t`, which is open in `𝓜_t`
(`isOpenEmbedding_chartSliceMap`), and for some `ε > 0` every point of that chart slice survives
until every time of `(t - ε, t + ε) ∩ I`. -/
theorem exists_chartSlice_survival_near {t : ℝ} (z : 𝓢.slice t) :
    ∃ φ ∈ 𝓢.atlas, ∃ ht : t ∈ φ.times, z ∈ range (𝓢.chartSliceMap ht) ∧ ∃ ε > 0,
      ∀ y ∈ range (𝓢.chartSliceMap ht), Ioo (t - ε) (t + ε) ∩ I ⊆ 𝓢.survivalTimes y := by
  obtain ⟨φ, hφ, ⟨b, ⟨s, hs⟩⟩, hb⟩ := 𝓢.exists_mem_range z
  obtain rfl : s = t := (φ.time_eq_of_apply_eq hb).symm.trans (𝓢.mem_slice.1 z.2)
  obtain ⟨ε, hε, hεφ⟩ := Metric.mem_nhdsWithin_iff.1 (φ.times_mem_nhdsWithin s hs)
  refine ⟨φ, hφ, hs, ⟨b, Subtype.ext hb⟩, ε, hε, ?_⟩
  rintro _ ⟨c, rfl⟩ r hr
  have hrφ : r ∈ φ.times := hεφ ⟨by rw [Real.ball_eq_Ioo]; exact hr.1, hr.2⟩
  exact (survivesTo_chart_of_mem_times hφ c hs hrφ).mem_survivalTimes

/-- **Survival maps are injective**: two points of one time slice that survive until `s` and have
the same position `x(s) = y(s)` are equal (uniqueness of worldlines, run backwards from `s`). -/
theorem eq_of_survivalPoint_eq {x y : 𝓜} (hxy : 𝓢.time x = 𝓢.time y) {s : ℝ}
    (hx : s ∈ 𝓢.survivalTimes x) (hy : s ∈ 𝓢.survivalTimes y)
    (h : 𝓢.survivalPoint x s = 𝓢.survivalPoint y s) : x = y := by
  obtain ⟨γ, hγ, hγx, hγs⟩ := survivesTo_survivalPoint hx
  obtain ⟨γ', hγ', hγ'y, hγ's⟩ := survivesTo_survivalPoint hy
  rw [← hxy] at hγ' hγ'y
  rw [← hγx, ← hγ'y]
  exact hγ.eqOn isPreconnected_uIcc hγ' right_mem_uIcc (hγs.trans (h.trans hγ's.symm))
    left_mem_uIcc

end ChartSurvival

section FlowBoxChart

/-- **Transfer of a chart representation to another atlas chart.** Let `φ₀(c, t)(r) = φ(θ c, r)`
for `c` near `c₀`, with `θ` a local diffeomorphism at `c₀`, and let `ψ` be an atlas chart through
`φ₀(c₀, t)(r)`. Then `φ₀(c, t)(s) = ψ(θ' c, s)` for `c` near `c₀` and every `s ∈ ψ.times`, with
`θ' = χ ∘ θ` a local diffeomorphism at `c₀`, where `χ` is the compatibility map of `φ` and `ψ`. -/
theorem exists_chartRep_of_chartRep {φ₀ φ ψ : SpacetimeChart I 𝓜 𝓢.time} {t : ℝ}
    (ht : t ∈ φ₀.times) {c₀ : φ₀.Carrier} (hφ : φ ∈ 𝓢.atlas) (hψ : ψ ∈ 𝓢.atlas) {r : ℝ}
    (hrφ : r ∈ φ.times) {θ : φ₀.Carrier → φ.Carrier}
    (hθ : IsLocalDiffeomorphAt (𝓡 φ₀.dim) (𝓡 φ.dim) ∞ θ c₀)
    (hrep : ∀ᶠ c in 𝓝 c₀, 𝓢.survivalPoint (φ₀ (c, ⟨t, ht⟩)) r = φ (θ c, ⟨r, hrφ⟩))
    (hmem : 𝓢.survivalPoint (φ₀ (c₀, ⟨t, ht⟩)) r ∈ range ψ) :
    ∃ θ' : φ₀.Carrier → ψ.Carrier, IsLocalDiffeomorphAt (𝓡 φ₀.dim) (𝓡 ψ.dim) ∞ θ' c₀ ∧
      ∀ᶠ c in 𝓝 c₀, ∀ s (hs : s ∈ ψ.times),
        𝓢.survivalPoint (φ₀ (c, ⟨t, ht⟩)) s = ψ (θ' c, ⟨s, hs⟩) := by
  obtain ⟨⟨b, ⟨r', hr'⟩⟩, hb⟩ := hmem
  have h₀ := hrep.self_of_nhds
  obtain rfl : r' = r := by
    have h1 := 𝓢.time_chart_apply ψ (b, ⟨r', hr'⟩)
    rw [hb, h₀, time_chart_apply] at h1
    exact h1.symm
  obtain ⟨χ, U, J', hU, hθU, -, hJ', -, -, hχ, -, hcomm⟩ :=
    𝓢.compatible φ hφ ψ hψ (θ c₀, ⟨r', hrφ⟩) (b, ⟨r', hr'⟩) (h₀.symm.trans hb.symm)
  have hrJ' : r' ∈ J' := mem_of_mem_nhdsWithin (φ.times_subset hrφ) hJ'
  refine ⟨χ ∘ θ, IsLocalDiffeomorphAt.comp (K := 𝓡 ψ.dim) (P := ψ.Carrier) hθ
    (hχ ⟨θ c₀, hθU⟩), ?_⟩
  filter_upwards [hrep, hθ.contMDiffAt.continuousAt.preimage_mem_nhds (hU.mem_nhds hθU)]
    with c hc hcU s hs
  exact survivalPoint_eq_chart_of_mem_times hψ hr'
    (hc.trans (hcomm (θ c) hcU r' hrφ hr' hrJ')) hs

/-- **FB-2, chart form: the flow-box representation read from a chart at the initial time.** Let
`x₀ = φ₀(c₀, t)` for an atlas chart `φ₀` survive on an interval `J ∋ t`, let `s₀ ∈ J`, and let `φ`
be any atlas chart through `x₀(s₀)`. Then there are an open `V ∋ c₀` and a map
`θ : M'_{φ₀} → M'_φ`, an injective local diffeomorphism on `V`, such that for `c ∈ V` the point
`φ₀(c, t)` survives until every time `r` of `φ.times` with `φ₀(c, t)(r) = φ(θ c, r)`.

Proof: the property "for some atlas chart `ψ` at time `s` and some local diffeomorphism `θ` at
`c₀`, `φ₀(c, t)(s') = ψ(θ c, s')` for `c` near `c₀` and all `s' ∈ ψ.times`" holds at `s = t`
(`θ = id`) and is locally constant on `J` (transfer through the compatibility maps at one time,
`exists_chartRep_of_chartRep`, using an atlas chart through `x₀(s)`); `J` is preconnected. -/
theorem exists_flowBoxRep_chart {φ₀ : SpacetimeChart I 𝓜 𝓢.time} (hφ₀ : φ₀ ∈ 𝓢.atlas) {t : ℝ}
    (ht : t ∈ φ₀.times) (c₀ : φ₀.Carrier) {J : Set ℝ} (hJ : J.OrdConnected) (htJ : t ∈ J)
    (hsurv : J ⊆ 𝓢.survivalTimes (φ₀ (c₀, ⟨t, ht⟩))) {s₀ : ℝ} (hs₀ : s₀ ∈ J)
    {φ : SpacetimeChart I 𝓜 𝓢.time} (hφ : φ ∈ 𝓢.atlas)
    (hmem : 𝓢.survivalPoint (φ₀ (c₀, ⟨t, ht⟩)) s₀ ∈ range φ) :
    ∃ V : Set φ₀.Carrier, IsOpen V ∧ c₀ ∈ V ∧ ∃ θ : φ₀.Carrier → φ.Carrier,
      IsLocalDiffeomorphOn (𝓡 φ₀.dim) (𝓡 φ.dim) ∞ θ V ∧ InjOn θ V ∧
      ∀ c ∈ V, ∀ r (hr : r ∈ φ.times), r ∈ 𝓢.survivalTimes (φ₀ (c, ⟨t, ht⟩)) ∧
        𝓢.survivalPoint (φ₀ (c, ⟨t, ht⟩)) r = φ (θ c, ⟨r, hr⟩) := by
  set x₀ := φ₀ (c₀, ⟨t, ht⟩) with hx₀
  let Q : ℝ → Prop := fun s => ∃ ψ ∈ 𝓢.atlas, s ∈ ψ.times ∧ ∃ θ : φ₀.Carrier → ψ.Carrier,
    IsLocalDiffeomorphAt (𝓡 φ₀.dim) (𝓡 ψ.dim) ∞ θ c₀ ∧ ∀ᶠ c in 𝓝 c₀, ∀ r (hr : r ∈ ψ.times),
      𝓢.survivalPoint (φ₀ (c, ⟨t, ht⟩)) r = ψ (θ c, ⟨r, hr⟩)
  have transfer : ∀ s, Q s → ∀ ψ ∈ 𝓢.atlas, 𝓢.survivalPoint x₀ s ∈ range ψ →
      ∃ θ : φ₀.Carrier → ψ.Carrier, IsLocalDiffeomorphAt (𝓡 φ₀.dim) (𝓡 ψ.dim) ∞ θ c₀ ∧
        ∀ᶠ c in 𝓝 c₀, ∀ r (hr : r ∈ ψ.times),
          𝓢.survivalPoint (φ₀ (c, ⟨t, ht⟩)) r = ψ (θ c, ⟨r, hr⟩) := by
    rintro s ⟨ψ', hψ', hsψ', θ, hθ, hrep⟩ ψ hψ hmem
    exact exists_chartRep_of_chartRep ht hψ' hψ hsψ' hθ (hrep.mono fun c hc => hc s hsψ') hmem
  have hQt : Q t := ⟨φ₀, hφ₀, ht, id,
    (Diffeomorph.refl (𝓡 φ₀.dim) φ₀.Carrier ∞).isLocalDiffeomorph c₀,
    Eventually.of_forall fun c r hr => (survivesTo_chart_of_mem_times hφ₀ c ht hr).survivalPoint_eq⟩
  have hJI : J ⊆ I := hsurv.trans (𝓢.survivalTimes_subset x₀)
  have hloc : ∀ s ∈ J, ∀ᶠ r in 𝓝[J] s, (Q s → Q r) ∧ (Q r → Q s) := by
    intro s hs
    obtain ⟨ψ, hψ, ⟨b, ⟨s', hs'⟩⟩, hb⟩ := 𝓢.exists_mem_range (𝓢.survivalPoint x₀ s)
    obtain rfl : s' = s :=
      (ψ.time_eq_of_apply_eq hb).symm.trans (𝓢.time_survivalPoint (hsurv hs))
    filter_upwards [nhdsWithin_mono s' hJI (ψ.times_mem_nhdsWithin s' hs'), self_mem_nhdsWithin]
      with r hrψ hrJ
    have hmemr : 𝓢.survivalPoint x₀ r ∈ range ψ :=
      ⟨(b, ⟨r, hrψ⟩), (survivalPoint_eq_chart hψ (hsurv hs) hs' hb.symm (hsurv hrJ) hrψ).symm⟩
    exact ⟨fun hQ => ⟨ψ, hψ, hrψ, transfer s' hQ ψ hψ ⟨_, hb⟩⟩,
      fun hQ => ⟨ψ, hψ, hs', transfer r hQ ψ hψ hmemr⟩⟩
  have hQs₀ : Q s₀ := hJ.isPreconnected.induction₂' (fun a b => Q a → Q b) hloc
    (fun _ _ _ _ _ _ h₁ h₂ h => h₂ (h₁ h)) htJ hs₀ hQt
  obtain ⟨θ, ⟨Φ, hc₀Φ, hθΦ⟩, hrep⟩ := transfer s₀ hQs₀ φ hφ hmem
  obtain ⟨O, hO, hOo, hc₀O⟩ := eventually_nhds_iff.1 hrep
  have hs₀φ : s₀ ∈ φ.times := by
    obtain ⟨⟨b, ⟨s', hs'⟩⟩, hb⟩ := hmem
    rw [← (φ.time_eq_of_apply_eq hb).symm.trans (𝓢.time_survivalPoint (hsurv hs₀))]
    exact hs'
  refine ⟨O ∩ Φ.source, hOo.inter Φ.open_source, ⟨hc₀O, hc₀Φ⟩, θ,
    fun c => ⟨Φ, c.2.2, hθΦ⟩, fun c hc c' hc' hcc' => ?_, fun c hc r hr => ?_⟩
  · have h1 := hO c hc.1 s₀ hs₀φ
    have h2 := hO c' hc'.1 s₀ hs₀φ
    rw [hcc'] at h1
    have := eq_of_survivalPoint_eq (by simp only [time_chart_apply])
      (mem_survivalTimes_of_survivalPoint_eq_chart hs₀φ h1)
      (mem_survivalTimes_of_survivalPoint_eq_chart hs₀φ h2) (h1.trans h2.symm)
    exact congrArg Prod.fst (φ₀.injective this)
  · have h := hO c hc.1 r hr
    exact ⟨mem_survivalTimes_of_survivalPoint_eq_chart hr h, h⟩

/-- **Atlas charts through two points of one worldline have the same dimension**: if
`x₀ = φ₀(c₀, t)` survives until `s` and `x₀(s)` lies in the atlas chart `φ`, then
`dim φ₀ = dim φ` (the chart-to-chart map of `exists_flowBoxRep_chart` is a local
diffeomorphism). -/
theorem dim_eq_of_survivalPoint_mem_range {φ₀ : SpacetimeChart I 𝓜 𝓢.time} (hφ₀ : φ₀ ∈ 𝓢.atlas)
    {t : ℝ} (ht : t ∈ φ₀.times) (c₀ : φ₀.Carrier) {s : ℝ}
    (hs : s ∈ 𝓢.survivalTimes (φ₀ (c₀, ⟨t, ht⟩))) {φ : SpacetimeChart I 𝓜 𝓢.time}
    (hφ : φ ∈ 𝓢.atlas) (hmem : 𝓢.survivalPoint (φ₀ (c₀, ⟨t, ht⟩)) s ∈ range φ) :
    φ₀.dim = φ.dim := by
  have htx : 𝓢.time (φ₀ (c₀, ⟨t, ht⟩)) = t := time_chart_apply _ _ _
  obtain ⟨V, -, hc₀V, θ, hθ, -⟩ := exists_flowBoxRep_chart hφ₀ ht c₀ ordConnected_uIcc
    left_mem_uIcc (fun r hr => mem_survivalTimes_of_mem_uIcc hs (by rw [htx]; exact hr))
    right_mem_uIcc hφ hmem
  exact dim_eq_of_isLocalDiffeomorphAt (hθ ⟨c₀, hc₀V⟩)

end FlowBoxChart

section FlowBoxSlice

/-- **FB-2, slice form, for a given chart.** Let `S` be an open subset of the slice `𝓜_t`, let
`y₀ ∈ S` survive on an interval `J ∋ t`, let `s₀ ∈ J`, and let `φ` be any atlas chart through
`y₀(s₀)`. Then there are an open neighbourhood `U ⊆ S` of `y₀` in `𝓜_t` and a map `θ`, continuous
on `U`, such that every `y ∈ U` survives until every time `r` of `φ.times` with
`y(r) = φ(θ y, r)`. (From `exists_flowBoxRep_chart` with an atlas chart `φ₀` through `y₀`:
`θ = θ' ∘ pr₁ ∘ φ₀⁻¹`.) -/
theorem exists_flowBoxRep_of_mem_range {t : ℝ} {S : Set 𝓜} (hS : S ⊆ 𝓢.slice t)
    (hSo : IsOpen (((↑) : 𝓢.slice t → 𝓜) ⁻¹' S)) {J : Set ℝ} (hJ : J.OrdConnected) (htJ : t ∈ J)
    {y₀ : 𝓜} (hy₀ : y₀ ∈ S) (hsurv : J ⊆ 𝓢.survivalTimes y₀) {s₀ : ℝ} (hs₀ : s₀ ∈ J)
    {φ : SpacetimeChart I 𝓜 𝓢.time} (hφ : φ ∈ 𝓢.atlas) (hmem : 𝓢.survivalPoint y₀ s₀ ∈ range φ) :
    ∃ U ⊆ S, IsOpen (((↑) : 𝓢.slice t → 𝓜) ⁻¹' U) ∧ y₀ ∈ U ∧ ∃ θ : 𝓜 → φ.Carrier,
      ContinuousOn θ U ∧ ∀ y ∈ U, ∀ r (hr : r ∈ φ.times), r ∈ 𝓢.survivalTimes y ∧
        𝓢.survivalPoint y r = φ (θ y, ⟨r, hr⟩) := by
  obtain ⟨φ₀, hφ₀, ⟨c₀, ⟨t', ht⟩⟩, hc₀⟩ := 𝓢.exists_mem_range y₀
  obtain rfl : t' = t := (φ₀.time_eq_of_apply_eq hc₀).symm.trans (hS hy₀)
  subst hc₀
  obtain ⟨V, hVo, hc₀V, θ', hθ', -, hrep⟩ :=
    exists_flowBoxRep_chart hφ₀ ht c₀ hJ htJ hsurv hs₀ hφ hmem
  have : Nonempty (φ₀.Carrier × φ₀.times) := ⟨(c₀, ⟨t', ht⟩)⟩
  set e := φ₀.isOpenEmbedding.toOpenPartialHomeomorph φ₀ with he
  have hsymm : ∀ c, e.symm (φ₀ (c, ⟨t', ht⟩)) = (c, ⟨t', ht⟩) := fun c =>
    φ₀.isOpenEmbedding.toOpenPartialHomeomorph_left_inv φ₀
  have himage : ((↑) : 𝓢.slice t' → 𝓜) ⁻¹' ((fun c => φ₀ (c, ⟨t', ht⟩)) '' V) =
      𝓢.chartSliceMap ht '' V := by
    ext z
    constructor
    · rintro ⟨c, hc, hcz⟩
      exact ⟨c, hc, Subtype.ext hcz⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c, hc, rfl⟩
  refine ⟨S ∩ (fun c => φ₀ (c, ⟨t', ht⟩)) '' V, inter_subset_left, ?_, ⟨hy₀, c₀, hc₀V, rfl⟩,
    fun y => θ' (e.symm y).1, ?_, ?_⟩
  · rw [preimage_inter, himage]
    exact hSo.inter ((𝓢.isOpenEmbedding_chartSliceMap ht).isOpenMap _ hVo)
  · refine hθ'.contMDiffOn.continuousOn.comp
      (continuous_fst.comp_continuousOn (e.continuousOn_symm.mono ?_)) ?_
    · rintro _ ⟨-, c, -, rfl⟩
      rw [he, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact ⟨_, rfl⟩
    · rintro _ ⟨-, c, hc, rfl⟩
      simp only [hsymm]
      exact hc
  · rintro _ ⟨-, c, hc, rfl⟩ r hr
    simp only [hsymm]
    exact hrep c hc r hr

/-- **FB-2, the flow-box representation** (scout S-FLOWBOX §2, slice form). Let `S` be an open
subset of the slice `𝓜_t`, let `y₀ ∈ S` survive on an interval `J ∋ t`, and let `s₀ ∈ J`. Then
there are an atlas chart `φ`, an open neighbourhood `U ⊆ S` of `y₀` in `𝓜_t`, a map `θ`
continuous on `U`, and a neighbourhood `J₀ = J ∩ φ.times` of `s₀` in `J` inside the chart
interval, with `y(r) = φ(θ y, r)` for all `y ∈ U`, `r ∈ J₀`. -/
theorem exists_flowBoxRep {t : ℝ} {S : Set 𝓜} (hS : S ⊆ 𝓢.slice t)
    (hSo : IsOpen (((↑) : 𝓢.slice t → 𝓜) ⁻¹' S)) {J : Set ℝ} (hJ : J.OrdConnected) (htJ : t ∈ J)
    {y₀ : 𝓜} (hy₀ : y₀ ∈ S) (hsurv : J ⊆ 𝓢.survivalTimes y₀) {s₀ : ℝ} (hs₀ : s₀ ∈ J) :
    ∃ φ ∈ 𝓢.atlas, ∃ U ⊆ S, IsOpen (((↑) : 𝓢.slice t → 𝓜) ⁻¹' U) ∧ y₀ ∈ U ∧
      ∃ θ : 𝓜 → φ.Carrier, ContinuousOn θ U ∧ ∃ J₀ ∈ 𝓝[J] s₀, ∃ hJ₀ : J₀ ⊆ φ.times,
        ∀ y ∈ U, ∀ r (hr : r ∈ J₀), 𝓢.survivalPoint y r = φ (θ y, ⟨r, hJ₀ hr⟩) := by
  obtain ⟨φ, hφ, ⟨b, ⟨s, hs⟩⟩, hb⟩ := 𝓢.exists_mem_range (𝓢.survivalPoint y₀ s₀)
  obtain rfl : s = s₀ := (φ.time_eq_of_apply_eq hb).symm.trans (𝓢.time_survivalPoint (hsurv hs₀))
  obtain ⟨U, hUS, hUo, hy₀U, θ, hθ, hrep⟩ :=
    exists_flowBoxRep_of_mem_range hS hSo hJ htJ hy₀ hsurv hs₀ hφ ⟨_, hb⟩
  have hJI : J ⊆ I := hsurv.trans (𝓢.survivalTimes_subset y₀)
  exact ⟨φ, hφ, U, hUS, hUo, hy₀U, θ, hθ, J ∩ φ.times,
    inter_mem self_mem_nhdsWithin (nhdsWithin_mono s hJI (φ.times_mem_nhdsWithin s hs)),
    inter_subset_right, fun y hy r hr => (hrep y hy r hr.2).2⟩

/-- **Survival maps are continuous**: on any subset `S` of the slice `𝓜_t` whose points survive
until time `s`, the survival map `y ↦ y(s)` is continuous. -/
theorem continuousOn_survivalPoint {t s : ℝ} {S : Set 𝓜} (hS : S ⊆ 𝓢.slice t)
    (hs : ∀ y ∈ S, s ∈ 𝓢.survivalTimes y) : ContinuousOn (fun y => 𝓢.survivalPoint y s) S := by
  intro y₀ hy₀
  have hty : 𝓢.time y₀ = t := hS hy₀
  obtain ⟨φ, hφ, ⟨b, ⟨s', hs'⟩⟩, hb⟩ := 𝓢.exists_mem_range (𝓢.survivalPoint y₀ s)
  obtain rfl : s' = s := (φ.time_eq_of_apply_eq hb).symm.trans (𝓢.time_survivalPoint (hs y₀ hy₀))
  obtain ⟨U, -, hUo, hy₀U, θ, hθ, hrep⟩ := exists_flowBoxRep_of_mem_range (S := 𝓢.slice t)
    subset_rfl (by rw [Subtype.coe_preimage_self]; exact isOpen_univ) ordConnected_uIcc
    left_mem_uIcc (y₀ := y₀) (hS hy₀) (fun r hr => mem_survivalTimes_of_mem_uIcc (hs y₀ hy₀)
      (by rw [hty]; exact hr)) right_mem_uIcc hφ ⟨_, hb⟩
  have hUS : U ∈ 𝓝[S] y₀ := by
    obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 hUo
    refine mem_of_superset (inter_mem_nhdsWithin S (hO.mem_nhds ?_)) fun y hy => ?_
    · have : (⟨y₀, hty⟩ : 𝓢.slice t) ∈ ((↑) : 𝓢.slice t → 𝓜) ⁻¹' U := hy₀U
      rw [← hOU] at this
      exact this
    · have : (⟨y, hS hy.1⟩ : 𝓢.slice t) ∈ ((↑) : 𝓢.slice t → 𝓜) ⁻¹' O := hy.2
      rw [hOU] at this
      exact this
  have hcont : ContinuousWithinAt (fun y => φ (θ y, ⟨s', hs'⟩)) S y₀ :=
    (φ.continuous.comp (Continuous.prodMk_left _)).continuousAt.comp_continuousWithinAt
      ((hθ y₀ hy₀U).mono_of_mem_nhdsWithin hUS)
  refine hcont.congr_of_eventuallyEq (mem_of_superset hUS fun y hy => (hrep y hy s' hs').2)
    (hrep y₀ hy₀U s' hs').2

/-- **The survival domain is open in the slice**: the points of `𝓜_t` that survive until time
`s` form an open subset of `𝓜_t`. -/
theorem isOpen_setOf_mem_survivalTimes (t s : ℝ) :
    IsOpen {y : 𝓢.slice t | s ∈ 𝓢.survivalTimes y} := by
  refine isOpen_iff_mem_nhds.2 fun y₀ (hy₀ : s ∈ 𝓢.survivalTimes y₀) => ?_
  obtain ⟨φ, hφ, ⟨b, ⟨s', hs'⟩⟩, hb⟩ := 𝓢.exists_mem_range (𝓢.survivalPoint y₀ s)
  obtain rfl : s' = s := (φ.time_eq_of_apply_eq hb).symm.trans (𝓢.time_survivalPoint hy₀)
  obtain ⟨U, -, hUo, hy₀U, θ, -, hrep⟩ := exists_flowBoxRep_of_mem_range (S := 𝓢.slice t)
    subset_rfl (by rw [Subtype.coe_preimage_self]; exact isOpen_univ) ordConnected_uIcc
    left_mem_uIcc (y₀ := y₀) y₀.2 (fun r hr => mem_survivalTimes_of_mem_uIcc hy₀
      (by rw [𝓢.mem_slice.1 y₀.2]; exact hr)) right_mem_uIcc hφ ⟨_, hb⟩
  exact mem_of_superset (hUo.mem_nhds hy₀U) fun y hy => (hrep y hy s' hs').1

/-- **The flow map is jointly continuous**: `(y, s) ↦ y(s)` is continuous on the set of pairs
with `y ∈ 𝓜_t` and `s ∈ I'_y` (near each pair it is `(y, s) ↦ φ(θ y, s)` for an atlas chart `φ`
and a continuous `θ`, by `exists_flowBoxRep_of_mem_range`). -/
theorem continuousOn_survivalPoint_prod (t : ℝ) :
    ContinuousOn (fun p : 𝓜 × ℝ => 𝓢.survivalPoint p.1 p.2)
      {p : 𝓜 × ℝ | 𝓢.time p.1 = t ∧ p.2 ∈ 𝓢.survivalTimes p.1} := by
  classical
  rintro ⟨y₀, s₀⟩ ⟨hty, hs₀⟩
  obtain ⟨φ, hφ, ⟨b, ⟨s', hs'⟩⟩, hb⟩ := 𝓢.exists_mem_range (𝓢.survivalPoint y₀ s₀)
  obtain rfl : s' = s₀ := (φ.time_eq_of_apply_eq hb).symm.trans (𝓢.time_survivalPoint hs₀)
  obtain ⟨U, -, hUo, hy₀U, θ, hθ, hrep⟩ := exists_flowBoxRep_of_mem_range (S := 𝓢.slice t)
    subset_rfl (by rw [Subtype.coe_preimage_self]; exact isOpen_univ) ordConnected_uIcc
    left_mem_uIcc (y₀ := y₀) hty (fun r hr => mem_survivalTimes_of_mem_uIcc hs₀
      (by rw [hty]; exact hr)) right_mem_uIcc hφ ⟨_, hb⟩
  set D := {p : 𝓜 × ℝ | 𝓢.time p.1 = t ∧ p.2 ∈ 𝓢.survivalTimes p.1}
  set N := {p : 𝓜 × ℝ | p.1 ∈ U ∧ p.2 ∈ φ.times}
  have hN : N ∈ 𝓝[D] (y₀, s') := by
    obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 hUo
    have hy₀O : y₀ ∈ O := by
      have : (⟨y₀, hty⟩ : 𝓢.slice t) ∈ ((↑) : 𝓢.slice t → 𝓜) ⁻¹' U := hy₀U
      rw [← hOU] at this
      exact this
    have h₁ : {p : 𝓜 × ℝ | p.1 ∈ O} ∈ 𝓝[D] (y₀, s') :=
      mem_nhdsWithin_of_mem_nhds (continuous_fst.continuousAt.preimage_mem_nhds
        (hO.mem_nhds hy₀O))
    have h₂ : {p : 𝓜 × ℝ | p.2 ∈ φ.times} ∈ 𝓝[D] (y₀, s') := by
      have hmap : Tendsto Prod.snd (𝓝[D] (y₀, s')) (𝓝[I] s') :=
        tendsto_nhdsWithin_iff.2 ⟨continuous_snd.continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun p hp =>
            𝓢.survivalTimes_subset p.1 hp.2⟩
      exact hmap (φ.times_mem_nhdsWithin s' hs')
    filter_upwards [h₁, h₂, self_mem_nhdsWithin] with p hp₁ hp₂ hpD
    refine ⟨?_, hp₂⟩
    have : (⟨p.1, hpD.1⟩ : 𝓢.slice t) ∈ ((↑) : 𝓢.slice t → 𝓜) ⁻¹' O := hp₁
    rw [hOU] at this
    exact this
  let G : 𝓜 × ℝ → 𝓜 := fun p => if h : p.2 ∈ φ.times then φ (θ p.1, ⟨p.2, h⟩) else y₀
  have hG : ContinuousOn G N := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hθN : Continuous fun q : N => θ q.1.1 :=
      hθ.comp_continuous (continuous_fst.comp continuous_subtype_val) fun q => q.2.1
    have heq : N.domRestrict G = fun q : N => φ (θ q.1.1, ⟨q.1.2, q.2.2⟩) := by
      funext q
      exact dite_eq_left q.2.2
    rw [heq]
    exact φ.continuous.comp (hθN.prodMk ((continuous_snd.comp continuous_subtype_val).subtype_mk
      fun q : N => q.2.2))
  have hGs : G (y₀, s') = 𝓢.survivalPoint y₀ s' := by
    simp only [G, dite_eq_left hs']
    exact ((hrep y₀ hy₀U s' hs').2).symm
  refine (((hG _ ⟨hy₀U, hs'⟩).mono_of_mem_nhdsWithin hN).congr_of_eventuallyEq ?_ hGs.symm)
  filter_upwards [hN] with p hp
  simp only [G, dite_eq_left hp.2]
  exact (hrep p.1 hp.1 p.2 hp.2).2

end FlowBoxSlice

end RicciFlowSpacetime

end RicciFlow.Geometry

end
