/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.RegularPartUnique
import RicciFlow.Bamler.Spacetime.RegularPartUniqueCore

/-!
# Theorem 9.12's uniqueness sentence: Claim 9.12.1 with a competing chart as source

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, journal
Theorem 9.12 (TeX `synthflow31-arxiv-2.tex` l.4969–4990): its closing sentence (l.4989), (b)
(l.4975–4976) and (c) (l.4977–4978); Claim 9.12.1 (l.5064–5066, proof to l.5089). Lane U2 (scout
S-912U, route F, items 2–3), checkpoint **U2-B**, on top of lane U1 (module `RegularPartUnique`)
and checkpoint U2-A (module `RegularPartUniqueCore`).

A competing structure on `R` has charts `κ : SpacetimeChart I F.regularPart τ` with the flow's
time function (`hτ`). As in U1, (b) is read chart-wise in the form of Definition 9.11 (3)
(l.4957), the hypothesis `hb`. (c) is read chart-wise in the form of Definition 9.11 (4)
(l.4958), the hypothesis `hc`: for every left-open subinterval `J` of `κ`'s interval, a bounded
heat flow over `J` pulled back by `κ` solves `κ`'s heat equation `∂_s v = Δ_{g'_κ, s} v`
classically on compact subintervals. Here `∂_s` is `κ`'s own time vector field, so `hc` is (c)
with the competing `∂_𝔱`.

## Main results

- `SpacetimeChart.isHeatOn_regularPartSlice_of_heatFlow`: `hc` gives (c) on every interval with
  an earlier time (the lower trim of `RegularChart.isHeatOn_of_heatFlow`).
- `SpacetimeChart.hasDerivAt_pullback_transitionCurve`: the source half of IC-18's heat-flow
  argument. If `κ(x, s) = ψ(γ s, s)` on `[t₀, r)`, then along `γ` every bounded heat flow from
  `t₀`, pulled back by the regular chart `ψ`, has at each `s ∈ (t₀, r)` its time derivative at the
  frozen point `γ(s)`. This is the hypothesis `hγ` of U2-A's core.
- `SpacetimeChart.exists_jointTransition_regularChart`: near a point `κ(y, t)` in the image of
  `ψ`, curves `c a` with `κ(a, s) = ψ(c a s, s)`, each continuous in `s`.
- `SpacetimeChart.exists_timeIndependentTransition`: **Claim 9.12.1 for a competing chart and a
  regular chart**, for flows that attain their initial data: if `κ(y, t) = ψ(z, t)`, then one map
  `χ` gives `κ(a, s) = ψ(χ a, s)` for all `a` near `y` and all `s` near `t`.

## Route

E2 (`hasDerivAt_pullback_transitionCurve`): `V = u ∘ κ` and `W = u ∘ ψ` are classical solutions
after `t₀` (`hc` through the heat wrapper, and Definition 9.11 (4) of `ψ`). At each `s`, U1's
`SpacetimeChart.exists_sliceTransition_regularChart_isometry` gives a local isometry `χ_s` with
`V(s) = W(s) ∘ χ_s` near `x`, so `∂_s V(s, x) = Δ V(s)(x) = Δ W(s)(γ s) = ∂_s W(s, γ s)`
(`laplacianAt_leviCivitaFamily_comp`). E4 (`exists_timeIndependentTransition`): real induction
(`eq_of_forall_right_locally_const`) on `J = I'_κ ∩ ψ.openTimes ∩ (t - ε, t + ε)` for E3's
curves `c a`; the right-local step is U2-A's core with E2 as `hγ`. Dimension `0` (discreteness)
and the case of no later time are as in IC-18. Copies of IC-18's `exists_transitionCurve` and
`exists_toSpaceTime_eq_right` are not needed.

## Fidelity

Claim 9.12.1 as printed (l.5065) is about two maps with Definition 9.11 (2)–(4) only. The source
`κ` here has exactly those: (2) from being a chart of `R` with its subspace topology (U1's
`SpacetimeChart.isOpenEmbedding_regularPartSlice`), (3) as `hb` and (4) as `hc`; Definition 9.11
(5) is not used. The target `ψ` stays a regular chart, because `InitialDataAttainment`
quantifies over regular charts.

## Labels

**P** for every theorem given its hypotheses, except `exists_timeIndependentTransition`: as a
form of Claim 9.12.1 for a chart without Definition 9.11 (5), it is **C** on the ground of Claim
9.12.1 and Theorem 9.12(a), since `InitialDataAttainment F` is added (IC-31, R-UNC);
`initialDataAttainment_of_isHConcentrated` gives it for `H`-concentrated flows. The chart-wise
readings of (b) and (c) are disclosed, not corrected. No new K and no new `def`; the lower-trim
lemma is a `private` copy of `RegularPart`'s.

## Gaps

- **The base-time step** (l.5078–5080) is not derived from Definition 9.11 (2)–(5): it is the
  hypothesis `InitialDataAttainment`, which fails for the ghost-sheet flow (S-TI3/V-TI3). For
  general metric flows the closing sentence is the recorded paper gap (S-TI3/V-TI3), deferred;
  it is not refuted.
- **R-U1 A9, no witness that (c) is needed.** R-MS's translated chart satisfies (a) and (b) with
  another `∂_𝔱`, so (c) is needed in the closing sentence. That witness, or any non-identity slice
  isometry, is not formalized in lane U2 (a later lane of about 150–300 lines). It is a gap.
-/

open Set Filter Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature RicciFlow.Geometry
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal

noncomputable section

universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ} {F : MetricFlow.{u} I} {τ : F.regularPart → ℝ}

/-! ### (c) on any interval with an earlier time -/

/-- The times of `A ∩ B` above some other time of `A ∩ B` form a left-open interval (a copy of
`RegularPart`'s private lower trim). -/
private theorem lowerTrim_props' {A B : Set ℝ} (hA : A.OrdConnected) (hB : B.OrdConnected) :
    let J : Set ℝ := {t | t ∈ A ∧ t ∈ B ∧ ∃ r, r ∈ A ∧ r ∈ B ∧ r < t}
    J.OrdConnected ∧ ∀ t ∈ J, ∃ r ∈ J, r < t := by
  refine ⟨⟨fun a ha b hb t ht => ⟨hA.out ha.1 hb.1 ht, hB.out ha.2.1 hb.2.1 ht, ?_⟩⟩,
    fun t ht => ?_⟩
  · obtain ⟨r, hrA, hrB, hra⟩ := ha.2.2
    exact ⟨r, hrA, hrB, hra.trans_le ht.1⟩
  · obtain ⟨r, hrA, hrB, hrt⟩ := ht.2.2
    have hm : (r + t) / 2 ∈ Icc r t := ⟨by linarith, by linarith⟩
    exact ⟨(r + t) / 2, ⟨hA.out hrA ht.1 hm, hB.out hrB ht.2.1 hm, r, hrA, hrB, by linarith⟩,
      by linarith⟩

/-- **Journal Theorem 9.12(c), chart-wise, for a competing chart** (TeX l.4977–4978; lane U2,
checkpoint U2-B). Let `κ` be a chart of a structure on `R` with the flow's time function that
satisfies `hc`, (c) in the form of Definition 9.11 (4) (l.4958). Let `u` be a uniformly bounded
heat flow on `X` over an interval `I'' ⊆ I`. On every `[c, d] ⊆ I'' ∩ I'_κ` with an earlier time
`s < c` of `I'' ∩ I'_κ`, every family `v` with `v_t = u_t ∘ κ_t` on `I'' ∩ I'_κ` solves
`∂_t v = Δ_{g'_κ, t} v` classically. This is `RegularChart.isHeatOn_of_heatFlow` with `hc` in
place of the chart's field (4). -/
theorem _root_.RicciFlow.Geometry.SpacetimeChart.isHeatOn_regularPartSlice_of_heatFlow
    (κ : SpacetimeChart I F.regularPart τ) (hτ : ∀ x, τ x = ((x : F.SpaceTime).time : ℝ))
    (hc : ∀ (J : Set ℝ) (hJ : J ⊆ κ.times), J.OrdConnected → (∀ t ∈ J, ∃ s ∈ J, s < t) →
      ∀ u : (F.restrict (hJ.trans κ.times_subset)).HeatFlow,
        (∃ C : ℝ, ∀ t y, |u.value t y| ≤ C) →
      ∀ v : ℝ → κ.Carrier → ℝ,
        (∀ (t : ℝ) (ht : t ∈ J) (y : κ.Carrier),
          v t y = u.value ⟨t, ht⟩ (κ.regularPartSlice hτ ⟨t, hJ ht⟩ y)) →
        ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
          IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily κ.metric) v)
    {I'' : Set ℝ} (hI'' : I'' ⊆ I) (hcon : I''.OrdConnected) (u : (F.restrict hI'').HeatFlow)
    (hu : ∃ C : ℝ, ∀ t y, |u.value t y| ≤ C) (v : ℝ → κ.Carrier → ℝ)
    (hv : ∀ (t : ℝ) (ht : t ∈ I'') (ht' : t ∈ κ.times) (y : κ.Carrier),
      v t y = u.value ⟨t, ht⟩ (κ.regularPartSlice hτ ⟨t, ht'⟩ y))
    {s c d : ℝ} (hs : s ∈ I'') (hs' : s ∈ κ.times) (hsc : s < c) (hd : d ∈ I'')
    (hd' : d ∈ κ.times) (hcd : c ≤ d) :
    IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily κ.metric) v := by
  obtain ⟨hJc, hJl⟩ := lowerTrim_props' hcon κ.ordConnected_times
  set J : Set ℝ := {t | t ∈ I'' ∧ t ∈ κ.times ∧ ∃ r, r ∈ I'' ∧ r ∈ κ.times ∧ r < t} with hJdef
  have hJI'' : J ⊆ I'' := fun t ht => ht.1
  have hJ : J ⊆ κ.times := fun t ht => ht.2.1
  have hcm : c ∈ Icc s d := ⟨hsc.le, hcd⟩
  have hcJ : c ∈ J := ⟨hcon.out hs hd hcm, κ.ordConnected_times.out hs' hd' hcm, s, hs, hs', hsc⟩
  have hdJ : d ∈ J := ⟨hd, hd', s, hs, hs', hsc.trans_le hcd⟩
  obtain ⟨C, hC⟩ := hu
  exact hc J hJ hJc hJl (u.restrict (F.restrict hI'') hJI'')
    ⟨C, fun t y => hC ⟨t, hJI'' t.2⟩ y⟩ v (fun t ht y => hv t ht.1 ht.2.1 y) c hcJ d hdJ hcd

/-! ### The source half of the heat-flow argument -/

/-- **The source half of Claim 9.12.1's heat-flow argument, for a competing chart** (journal
Theorem 9.12, proof of Claim 9.12.1, TeX l.5064–5089; lane U2, checkpoint U2-B). Let `κ` be a
chart of a structure on `R` with the flow's time function, satisfying (b) and (c) chart-wise
(`hb`, `hc`), and `ψ` a regular chart. Suppose `κ(x, s) = ψ(γ s, s)` for `s ∈ [t₀, r)`, with
`t₀, r` in both chart intervals. Then for every uniformly bounded heat flow `u` over
`I'_ψ ∩ [t₀, ∞)` and every `s ∈ (t₀, r)`, the pullback `W = u ∘ ψ` satisfies
`d/ds' W(s', γ s')|_{s'=s} = ∂_s W(s, γ s)`: the hypothesis `hγ` of
`RegularChart.eventually_curve_eq_of_hasDerivAt_pullback`. Definition 9.11 (5) of `κ` is not used:
the metric enters through U1's slice isometry `χ_s` at the single time `s`. -/
theorem _root_.RicciFlow.Geometry.SpacetimeChart.hasDerivAt_pullback_transitionCurve
    (κ : SpacetimeChart I F.regularPart τ) (hτ : ∀ x, τ x = ((x : F.SpaceTime).time : ℝ))
    (hb : ∀ (s : κ.times) (p : κ.Carrier), ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      edist (κ.regularPartSlice hτ s a) (κ.regularPartSlice hτ s b) =
        riemannianEDistOf (I := 𝓡 κ.dim) (κ.metric s) a b)
    (hc : ∀ (J : Set ℝ) (hJ : J ⊆ κ.times), J.OrdConnected → (∀ t ∈ J, ∃ s ∈ J, s < t) →
      ∀ u : (F.restrict (hJ.trans κ.times_subset)).HeatFlow,
        (∃ C : ℝ, ∀ t y, |u.value t y| ≤ C) →
      ∀ v : ℝ → κ.Carrier → ℝ,
        (∀ (t : ℝ) (ht : t ∈ J) (y : κ.Carrier),
          v t y = u.value ⟨t, ht⟩ (κ.regularPartSlice hτ ⟨t, hJ ht⟩ y)) →
        ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
          IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily κ.metric) v)
    (ψ : F.RegularChart) {t₀ r : ℝ} (h0κ : t₀ ∈ κ.times) (h0ψ : t₀ ∈ ψ.times)
    (hrκ : r ∈ κ.times) (hrψ : r ∈ ψ.times) {x : κ.Carrier} {γ : ℝ → ψ.Carrier}
    (hγ : ∀ (s : ℝ) (hsκ : s ∈ κ.times) (hsψ : s ∈ ψ.times), t₀ ≤ s → s < r →
      ((κ (x, ⟨s, hsκ⟩) : F.regularPart) : F.SpaceTime) = ψ.toSpaceTime (γ s, ⟨s, hsψ⟩))
    (u : (F.restrict (ψ.times_inter_Ici_subset t₀)).HeatFlow)
    (hu : ∃ C : ℝ, ∀ t y, |u.value t y| ≤ C) {s : ℝ} (hs : s ∈ Ioo t₀ r) :
    HasDerivAt (fun s' => ψ.pullback (ψ.times_inter_Ici_subset t₀) u s' (γ s'))
      (deriv (fun s' => ψ.pullback (ψ.times_inter_Ici_subset t₀) u s' (γ s)) s) s := by
  classical
  have htr : t₀ < r := hs.1.trans hs.2
  have hIκ : Icc t₀ r ⊆ κ.times := κ.ordConnected_times.out h0κ hrκ
  have hIψ : Icc t₀ r ⊆ ψ.times := ψ.ordConnected_times.out h0ψ hrψ
  have hJc : (ψ.times ∩ Ici t₀).OrdConnected := ψ.ordConnected_times.inter ordConnected_Ici
  have hJmem : ∀ s', t₀ ≤ s' → s' ≤ r → s' ∈ ψ.times ∩ Ici t₀ :=
    fun s' h1 h2 => ⟨hIψ ⟨h1, h2⟩, h1⟩
  set W : ℝ → ψ.Carrier → ℝ := ψ.pullback (ψ.times_inter_Ici_subset t₀) u with hWdef
  let V : ℝ → κ.Carrier → ℝ := fun s' a =>
    if h : s' ∈ ψ.times ∩ Ici t₀ ∧ s' ∈ κ.times then
      u.value ⟨s', h.1⟩ (κ.regularPartSlice hτ ⟨s', h.2⟩ a) else 0
  have hV : ∀ (s' : ℝ) (h1 : s' ∈ ψ.times ∩ Ici t₀) (h2 : s' ∈ κ.times) (a : κ.Carrier),
      V s' a = u.value ⟨s', h1⟩ (κ.regularPartSlice hτ ⟨s', h2⟩ a) := fun s' h1 h2 _ =>
    dite_eq_left ⟨h1, h2⟩
  have hcd : (t₀ + s) / 2 ≤ (s + r) / 2 := by linarith [hs.1, hs.2]
  have hsreg : s ∈ (RealTimeInterval.closed ((t₀ + s) / 2) ((s + r) / 2) hcd).regular :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hscar : s ∈ (RealTimeInterval.closed ((t₀ + s) / 2) ((s + r) / 2) hcd).carrier :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hdmem : (s + r) / 2 ∈ ψ.times ∩ Ici t₀ :=
    hJmem _ (by linarith [hs.1]) (by linarith [hs.2])
  have hdI : (s + r) / 2 ∈ Icc t₀ r := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hWh : IsHeatOn (RealTimeInterval.closed _ _ hcd) (leviCivitaFamily ψ.metric) W :=
    ψ.isHeatOn_of_heatFlow (ψ.times_inter_Ici_subset t₀) hJc u hu W
      (fun t ht ht' y => ψ.pullback_of_mem _ u ht ht' y) (hJmem t₀ le_rfl htr.le) h0ψ
      (by linarith [hs.1]) hdmem (hIψ hdI) hcd
  have hVh : IsHeatOn (RealTimeInterval.closed _ _ hcd) (leviCivitaFamily κ.metric) V :=
    κ.isHeatOn_regularPartSlice_of_heatFlow hτ hc (ψ.times_inter_Ici_subset t₀) hJc u hu V
      (fun t ht ht' y => hV t ht ht' y) (hJmem t₀ le_rfl htr.le) h0κ (by linarith [hs.1])
      hdmem (hIκ hdI) hcd
  have hsκ : s ∈ κ.times := hIκ ⟨hs.1.le, hs.2.le⟩
  have hsψ : s ∈ ψ.times := hIψ ⟨hs.1.le, hs.2.le⟩
  have hsJ : s ∈ ψ.times ∩ Ici t₀ := ⟨hsψ, hs.1.le⟩
  obtain ⟨-, χ, U, hU, hxU, hχx, hformU, hdiff, hiso⟩ :=
    κ.exists_sliceTransition_regularChart_isometry hτ ψ hsκ hsψ (hb ⟨s, hsκ⟩)
      (hγ s hsκ hsψ hs.1.le hs.2)
  have hWs : ContMDiff (𝓡 ψ.dim) 𝓘(ℝ, ℝ) ∞ (W s) := hWh.sliceSmooth s hscar
  have hVs : ContMDiff (𝓡 κ.dim) 𝓘(ℝ, ℝ) ∞ (V s) := hVh.sliceSmooth s hscar
  have hev : V s =ᶠ[𝓝 x] W s ∘ χ := Filter.eventually_of_mem (hU.mem_nhds hxU) fun a ha => by
    have hsl : κ.regularPartSlice hτ ⟨s, hsκ⟩ a = ψ.slice ⟨s, hsψ⟩ (χ a) :=
      κ.regularPartSlice_eq_of_coe_eq hτ (hformU a ha)
    change V s a = W s (χ a)
    rw [hV s hsJ hsκ a, hWdef, ψ.pullback_of_mem _ u hsJ hsψ, hsl]
  have hχsm : ContMDiffAt (𝓡 κ.dim) (𝓡 ψ.dim) ∞ χ x := (hdiff ⟨x, hxU⟩).contMDiffAt
  have hlap : laplacianAt (leviCivitaFamily κ.metric) s (V s) x =
      laplacianAt (leviCivitaFamily ψ.metric) s (W s) (γ s) := by
    have h1 : laplacianAt (leviCivitaFamily κ.metric) s (V s) x =
        laplacianAt (leviCivitaFamily κ.metric) s (W s ∘ χ) x :=
      DifferentialGeometry.Geometry.Operator.laplacian_congr_of_eventuallyEq _ _
        hVs.contMDiffAt (hWs.contMDiffAt.comp x hχsm) hev
    rw [h1, laplacianAt_leviCivitaFamily_comp κ.metric ψ.metric s hU hdiff hiso hWs hxU, hχx]
  have hWd := hWh.equation s hsreg (γ s)
  have hVd := hVh.equation s hsreg x
  have h1 : HasDerivAt (fun s' => V s' x) (deriv (fun s' => W s' (γ s)) s) s := by
    rw [hWd.deriv, ← hlap]
    simpa using hVd
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with s' hs'
  have hs'κ : s' ∈ κ.times := hIκ ⟨hs'.1.le, hs'.2.le⟩
  have hs'ψ : s' ∈ ψ.times := hIψ ⟨hs'.1.le, hs'.2.le⟩
  have hs'J : s' ∈ ψ.times ∩ Ici t₀ := ⟨hs'ψ, hs'.1.le⟩
  have hsl : κ.regularPartSlice hτ ⟨s', hs'κ⟩ x = ψ.slice ⟨s', hs'ψ⟩ (γ s') :=
    κ.regularPartSlice_eq_of_coe_eq hτ (hγ s' hs'κ hs'ψ hs'.1.le hs'.2)
  change W s' (γ s') = V s' x
  rw [hWdef, ψ.pullback_of_mem _ u hs'J hs'ψ, hV s' hs'J hs'κ x, hsl]

/-! ### The joint transition -/

/-- **The joint transition from a competing chart to a regular chart** (journal Theorem 9.12,
proof of Claim 9.12.1, TeX l.5064–5089; lane U2, checkpoint U2-B). Let `κ` be a chart of a
structure on `R` with the flow's time function and `ψ` a regular chart, and let `κ(y, t)` lie in
the image of `ψ`. Then there are a neighbourhood `U` of `y`, an `ε > 0` and curves `c a` in
`M'_ψ`, continuous on `I'_κ ∩ (t - ε, t + ε)`, with `κ(a, s) = ψ(c a s, s)` for all `a ∈ U` and
all `s` in both chart intervals with `|s - t| < ε`. This is `RegularChart.exists_jointTransition`
with `κ` as source; it uses only the continuity of `κ` and the time function. -/
theorem _root_.RicciFlow.Geometry.SpacetimeChart.exists_jointTransition_regularChart
    (κ : SpacetimeChart I F.regularPart τ) (hτ : ∀ x, τ x = ((x : F.SpaceTime).time : ℝ))
    (ψ : F.RegularChart) {t : ℝ} (htκ : t ∈ κ.times) {y : κ.Carrier}
    (hy : ((κ (y, ⟨t, htκ⟩) : F.regularPart) : F.SpaceTime) ∈ range ψ.toSpaceTime) :
    ∃ (c : κ.Carrier → ℝ → ψ.Carrier) (U : Set κ.Carrier) (ε : ℝ), U ∈ 𝓝 y ∧ 0 < ε ∧
      ∀ a ∈ U, ContinuousOn (c a) (κ.times ∩ Ioo (t - ε) (t + ε)) ∧
        ∀ (s : ℝ) (hsκ : s ∈ κ.times) (hsψ : s ∈ ψ.times), |s - t| < ε →
          ((κ (a, ⟨s, hsκ⟩) : F.regularPart) : F.SpaceTime) =
            ψ.toSpaceTime (c a s, ⟨s, hsψ⟩) := by
  classical
  obtain ⟨⟨z₀, s₀⟩, hz₀⟩ := hy
  have : Nonempty (ψ.Carrier × ψ.times) := ⟨(z₀, s₀)⟩
  have hψe := ψ.isOpenEmbedding_toSpaceTime
  set e := hψe.toOpenPartialHomeomorph ψ.toSpaceTime with he
  have htarget : e.target = range ψ.toSpaceTime := hψe.toOpenPartialHomeomorph_target
  set K : κ.Carrier × κ.times → F.SpaceTime := fun p => ((κ p : F.regularPart) : F.SpaceTime)
    with hKdef
  have hKc : Continuous K := continuous_subtype_val.comp κ.continuous
  set c : κ.Carrier → ℝ → ψ.Carrier := fun a s =>
    if hs : s ∈ κ.times then (e.symm (K (a, ⟨s, hs⟩))).1 else z₀ with hcdef
  have hcs : ∀ a s (hs : s ∈ κ.times), c a s = (e.symm (K (a, ⟨s, hs⟩))).1 :=
    fun a s hs => by
      rw [hcdef]
      exact dite_eq_left hs
  have hopen : IsOpen (K ⁻¹' e.target) := e.open_target.preimage hKc
  have hmem : (y, (⟨t, htκ⟩ : κ.times)) ∈ K ⁻¹' e.target := by
    rw [mem_preimage, htarget]
    exact ⟨_, hz₀⟩
  obtain ⟨U, V, hUo, hVo, hyU, htV, hUV⟩ := isOpen_prod_iff.1 hopen y ⟨t, htκ⟩ hmem
  obtain ⟨ε, hε, hballV⟩ := Metric.isOpen_iff.1 hVo ⟨t, htκ⟩ htV
  refine ⟨c, U, ε, hUo.mem_nhds hyU, hε, fun a ha => ?_⟩
  have hin : ∀ s (hsκ : s ∈ κ.times), |s - t| < ε → K (a, ⟨s, hsκ⟩) ∈ e.target :=
    fun s hsκ hs =>
      hUV ⟨ha, hballV (by rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]; exact hs)⟩
  refine ⟨fun s hs => ?_, fun s hsκ hsψ hs => ?_⟩
  · have hsκ : s ∈ κ.times := hs.1
    have habs : |s - t| < ε := abs_lt.2 ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩
    refine ContinuousWithinAt.mono ?_ inter_subset_left
    rw [continuousWithinAt_iff_continuousAt_domRestrict _ hsκ]
    have hres : κ.times.domRestrict (c a) = fun s' : κ.times => (e.symm (K (a, s'))).1 := by
      funext s'
      exact hcs a s' s'.2
    rw [hres]
    have hcc : Continuous fun s' : κ.times => K (a, s') :=
      hKc.comp (Continuous.prodMk_right a)
    exact continuous_fst.continuousAt.comp (ContinuousAt.comp
      (f := fun s' : κ.times => K (a, s')) (x := ⟨s, hsκ⟩)
      (e.continuousAt_symm (hin s hsκ habs)) hcc.continuousAt)
  · have hright : ψ.toSpaceTime (e.symm (K (a, ⟨s, hsκ⟩))) = K (a, ⟨s, hsκ⟩) :=
      hψe.toOpenPartialHomeomorph_right_inv _ (htarget ▸ hin s hsκ hs)
    have htime : (e.symm (K (a, ⟨s, hsκ⟩))).2 = ⟨s, hsψ⟩ := by
      apply Subtype.ext
      have h1 : (((ψ.toSpaceTime (e.symm (K (a, ⟨s, hsκ⟩)))).time : ℝ)) =
          (((K (a, ⟨s, hsκ⟩)).time : ℝ)) :=
        congrArg (fun q : F.SpaceTime => (q.time : ℝ)) hright
      exact h1.trans ((hτ _).symm.trans (κ.time_toFun (a, ⟨s, hsκ⟩)))
    calc ((κ (a, ⟨s, hsκ⟩) : F.regularPart) : F.SpaceTime) = K (a, ⟨s, hsκ⟩) := rfl
      _ = ψ.toSpaceTime (e.symm (K (a, ⟨s, hsκ⟩))) := hright.symm
      _ = ψ.toSpaceTime (c a s, ⟨s, hsψ⟩) := by rw [hcs a s hsκ, ← htime]

/-! ### Claim 9.12.1 for a competing chart and a regular chart -/

/-- **Claim 9.12.1 for a competing chart and a regular chart** (journal Theorem 9.12, Claim 9.12.1,
TeX l.5064–5089; lane U2, checkpoint U2-B). Let `F` attain its initial data, `κ` a chart of a
structure on `R` with the flow's time function satisfying (b) and (c) chart-wise (`hb`, `hc`),
and `ψ` a regular chart. If `κ(y, t) = ψ(z, t)` with `t` in the relative interior `ψ.openTimes`
of `I'_ψ` in `I`, then there are one map `χ : M'_κ → M'_ψ`, a neighbourhood `U` of `y` and a
neighbourhood `J` of `t` in `I` with `κ(a, s) = ψ(χ a, s)` for all `a ∈ U` and all `s ∈ J` in
both chart intervals. This is the conclusion of `TransitionsTimeIndependent` for the pair
`(κ, ψ)`, with the source `κ` carrying Definition 9.11 (2)–(4) only, as in the printed claim
(l.5065). -/
theorem _root_.RicciFlow.Geometry.SpacetimeChart.exists_timeIndependentTransition
    (hatt : F.InitialDataAttainment) (κ : SpacetimeChart I F.regularPart τ)
    (hτ : ∀ x, τ x = ((x : F.SpaceTime).time : ℝ))
    (hb : ∀ (s : κ.times) (p : κ.Carrier), ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      edist (κ.regularPartSlice hτ s a) (κ.regularPartSlice hτ s b) =
        riemannianEDistOf (I := 𝓡 κ.dim) (κ.metric s) a b)
    (hc : ∀ (J : Set ℝ) (hJ : J ⊆ κ.times), J.OrdConnected → (∀ t ∈ J, ∃ s ∈ J, s < t) →
      ∀ u : (F.restrict (hJ.trans κ.times_subset)).HeatFlow,
        (∃ C : ℝ, ∀ t y, |u.value t y| ≤ C) →
      ∀ v : ℝ → κ.Carrier → ℝ,
        (∀ (t : ℝ) (ht : t ∈ J) (y : κ.Carrier),
          v t y = u.value ⟨t, ht⟩ (κ.regularPartSlice hτ ⟨t, hJ ht⟩ y)) →
        ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
          IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily κ.metric) v)
    (ψ : F.RegularChart) {y : κ.Carrier} {z : ψ.Carrier} {t : ℝ} (htκ : t ∈ κ.times)
    (htψ : t ∈ ψ.openTimes)
    (hyz : ((κ (y, ⟨t, htκ⟩) : F.regularPart) : F.SpaceTime) = ψ.toSpaceTime (z, ⟨t, htψ.1⟩)) :
    ∃ χ : κ.Carrier → ψ.Carrier, ∃ U ∈ 𝓝 y, ∃ J ∈ 𝓝[I] t, ∀ a ∈ U, ∀ (s : ℝ)
      (hsκ : s ∈ κ.times) (hsψ : s ∈ ψ.times), s ∈ J →
        ((κ (a, ⟨s, hsκ⟩) : F.regularPart) : F.SpaceTime) = ψ.toSpaceTime (χ a, ⟨s, hsψ⟩) := by
  obtain ⟨c, U, ε, hU, hε, hc'⟩ :=
    κ.exists_jointTransition_regularChart hτ ψ htκ ⟨(z, ⟨t, htψ.1⟩), hyz.symm⟩
  set J := κ.times ∩ ψ.openTimes ∩ Ioo (t - ε) (t + ε) with hJdef
  have hJc : J.OrdConnected :=
    (κ.ordConnected_times.inter ψ.ordConnected_openTimes).inter ordConnected_Ioo
  have hJ : J ∈ 𝓝[I] t :=
    inter_mem (inter_mem (κ.times_mem_nhdsWithin t htκ) (ψ.openTimes_mem_nhdsWithin t htψ))
      (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)))
  have htJ : t ∈ J := ⟨⟨htκ, htψ⟩, by linarith, by linarith⟩
  have hJabs : ∀ s ∈ J, |s - t| < ε := fun s hs =>
    abs_lt.2 ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩
  refine ⟨fun a => c a t, U, hU, J, hJ, fun a ha s hsκ hsψ hsJ => ?_⟩
  obtain ⟨hcont, hform⟩ := hc' a ha
  have hconst : ∀ s ∈ J, ∀ r ∈ J, c a r = c a s := by
    refine RicciFlow.Analysis.eq_of_forall_right_locally_const hJc
      (hcont.mono fun s hs => ⟨hs.1.1, hs.2⟩) fun s hs => ?_
    have hsκ : s ∈ κ.times := hs.1.1
    have hsψ : s ∈ ψ.times := ψ.openTimes_subset hs.1.2
    by_cases hdim : ψ.dim = 0
    · have hev : c a ⁻¹' {c a s} ∈ 𝓝[κ.times ∩ Ioo (t - ε) (t + ε)] s :=
        hcont s ⟨hsκ, hs.2⟩ ((isOpen_singleton_of_eq_zero hdim (c a s)).mem_nhds rfl)
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
      refine ⟨δ, hδ, fun r hr hsr hrδ => hsub ⟨?_, hr.1.1, hr.2⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    · by_cases hlater : ∃ r ∈ J, s < r
      · obtain ⟨r, hrJ, hsr⟩ := hlater
        have hrκ : r ∈ κ.times := hrJ.1.1
        have hrψ : r ∈ ψ.times := ψ.openTimes_subset hrJ.1.2
        have hIJ : Icc s r ⊆ J := hJc.out hs hrJ
        have hγ : ∀ (s' : ℝ) (hs'κ : s' ∈ κ.times) (hs'ψ : s' ∈ ψ.times), s ≤ s' → s' < r →
            ((κ (a, ⟨s', hs'κ⟩) : F.regularPart) : F.SpaceTime) =
              ψ.toSpaceTime (c a s', ⟨s', hs'ψ⟩) := fun s' hs'κ hs'ψ h1 h2 =>
          hform s' hs'κ hs'ψ (hJabs s' (hIJ ⟨h1, h2.le⟩))
        have hγc : Tendsto (c a) (𝓝[≥] s) (𝓝 (c a s)) := by
          have h1 : ContinuousWithinAt (c a) (Ico s r) s :=
            (hcont s ⟨hsκ, hs.2⟩).mono fun s' hs' =>
              ⟨(hIJ ⟨hs'.1, hs'.2.le⟩).1.1, (hIJ ⟨hs'.1, hs'.2.le⟩).2⟩
          rw [ContinuousWithinAt, nhdsWithin_Ico_eq_nhdsGE hsr] at h1
          exact h1
        obtain ⟨δ, hδ, hδeq⟩ := RegularChart.eventually_curve_eq_of_hasDerivAt_pullback hatt ψ
          hsψ hrψ hsr hdim (z := c a s) (γ := c a) rfl hγc fun u hu s' hs' =>
            κ.hasDerivAt_pullback_transitionCurve hτ hb hc ψ hsκ hsψ hrκ hrψ hγ u hu hs'
        exact ⟨δ, hδ, fun r' _ hsr' hr'δ => hδeq r' hsr' hr'δ⟩
      · push Not at hlater
        refine ⟨1, one_pos, fun r hr hsr _ => ?_⟩
        rw [le_antisymm (hlater r hr) hsr]
  rw [hform s hsκ hsψ (hJabs s hsJ), hconst t htJ s hsJ]

end Bamler.MetricFlow

end
