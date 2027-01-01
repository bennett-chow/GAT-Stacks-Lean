/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDerived

/-!
# Theorem 9.21(b) for a pair of atlas members (lane item A5)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Theorem 9.21(b) (`Thm_smooth_convergence`, arXiv v2 `synthflow31-arxiv-2.tex`) in the owner's
atlas form (`ConvergenceChart`, frozen in `ConvergenceChart`): convergence of the heat kernels
`K^n(ψ_n x, ψ_n y) → K^∞(x, y)` at a point `x` of one atlas member and a point `y` of another,
with V-9's sign `t(y) < t(x)` (the project notes, Claim 4(b)).

The route is scout S-L9's (the project notes, probe l.410): the stage points
`x_n = ψ_n(x)` converge to `x` within the correspondence by the field (c) of the first member,
and the derived assertion (e) of the second member (A0c, `ConvergenceChart.heatKernel_tendsto`),
which is the paper's proof of (b) from (c) and (e), is evaluated at `y`.

## The domain

The derived (e) is `C^∞_loc` convergence at the interior chart times, so the route reaches the
times `t ∈ interior Kβ.lim.times`. For `t < s` with `s` a time of `I^∞` and `I^∞` left-open these
are exactly the relatively interior chart times `RegularChart.openTimes`, i.e. the chart points
at which the chart witnesses regularity (Definition 9.11); the paper's (b) is stated on
`U_i ⊆ R* ⊆ R^∞`. F0's predicate `HeatKernelPairTendsto` takes every `t ∈ Kβ.lim.times`, and
under `Setting` this is no stronger (review R-A35): a chart time `t < s` of a member with a point
is interior to the member's chart times (no right end, by the full support of the conjugate flow
and H-concentration; no left end, by an H-centre at a slightly earlier time). The endpoint case is
therefore vacuous, F0's predicate is equivalent to the headline, and the `openTimes` premise is a
restriction of the proof route, not a correction of the statement (P-A35's `the project notes`, §2, called
F0's predicate over-strong at chart endpoints; R-A35 withdrew that). So:

- `ConvergenceChart.heatKernel_pair_tendsto` takes `t ∈ Kβ.lim.openTimes`;
- `ConvergenceChart.heatKernelPairTendsto_of_times_subset_openTimes` and
  `ConvergenceChart.heatKernelPairTendsto_of_isOpen` give F0's `HeatKernelPairTendsto Kα Kβ` when
  the times of the second member are relatively open (L7's members have the times `Ioo D.lo D.hi`;
  review R-L9B, A2, opens A2's members with `ConvergenceChart.restrict` at
  `T = interior K.lim.times`). F0's predicate for every pair of members needs only the two
  endpoint lemmas above (review R-A35, A1).

## Main results

- `RegularChart.mem_interior_times_of_mem_openTimes` (generic): a relatively interior chart time
  with times of `I` on both sides is interior to the chart times.
- `ConvergenceChart.heatKernel_pair_tendsto_of_mem_interior`: the convergence at one pair with an
  interior time `t`. The stage points must form a total sequence, and the stage flows need not have
  points at the early stages, so the argument runs on the members shifted past the stage from which
  `s` is a stage-chart time (`ConvergenceChart.comp`, `Setting.comp_strictMono`) and returns by
  `Filter.eventually_of_eventually_add`.
- `ConvergenceChart.heatKernel_pair_tendsto` (headline) and the two corollaries above.

## Labels

`heatKernel_pair_tendsto`, `heatKernelPairTendsto_of_times_subset_openTimes` and
`heatKernelPairTendsto_of_isOpen` are **C given** their hypotheses (two atlas members, `Setting`,
and for the corollaries relatively open times of the second member): Theorem 9.21(b) in the
subsequential atlas form with F0's pointwise (b), and V-9's sign `t < s`; the grounds are these
statement-level corrections. The `openTimes` premise is a route restriction, not a ground (review
R-A35). The other two results are **P**.
-/

open Set Filter Topology
open scoped NNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow

/-- **A relatively interior chart time with times of `I` on both sides is interior**: if `I` is
order-connected and `a < t < b` with `a, b ∈ I`, then `I` is a neighbourhood of `t`, so the chart
times, a neighbourhood of `t` in `I` (`RegularChart.openTimes`), are a neighbourhood of `t` in `ℝ`.
Infrastructure (P). -/
theorem RegularChart.mem_interior_times_of_mem_openTimes {I : Set ℝ} {F : MetricFlow.{u} I}
    (φ : F.RegularChart) (hI : I.OrdConnected) {a b t : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (hat : a < t) (htb : t < b) (ht : t ∈ φ.openTimes) : t ∈ interior φ.times := by
  have hIt : I ∈ 𝓝 t :=
    mem_of_superset (Ioo_mem_nhds hat htb) (Ioo_subset_Icc_self.trans (hI.out ha hb))
  rw [mem_interior_iff_mem_nhds, ← nhdsWithin_eq_nhds.mpr hIt]
  exact ht.2

end Bamler.MetricFlow

namespace Bamler.MetricFlow.SmoothConvergence

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **Theorem 9.21(b) at one pair, at an interior chart time** (scout S-L9's route, probe l.410):
for atlas members `Kα`, `Kβ`, chart points `x = Kα.lim(p, s)` and `y = Kβ.lim(q, t)` with
`t < s` (V-9's sign) and `t` interior to the chart times of `Kβ`, the heat kernels of the regular
parts at the stage points `(ψ_n x, ψ_n y)` converge to `K^∞(x, y)`. The stage points
`x_n = ψ_n x` converge to `x` within the correspondence by (c) of `Kα`
(`ConvergenceChart.convergesIff_self`, constant chart coordinates), and Theorem 9.21(e) of `Kβ`
(`ConvergenceChart.heatKernel_tendsto`) is evaluated at `(t, q)`; both run on the members shifted
past the first stages, so that the stage points form a total sequence. Infrastructure (P). -/
theorem ConvergenceChart.heatKernel_pair_tendsto_of_mem_interior {H : ℝ≥0}
    (hS : Setting P C J H) (Kα Kβ : ConvergenceChart P C J) (p : Kα.lim.Carrier)
    (q : Kβ.lim.Carrier) {s t : ℝ} (hs : s ∈ Kα.lim.times) (ht : t ∈ Kβ.lim.times)
    (hti : t ∈ interior Kβ.lim.times) (hts : t < s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (hsn : s ∈ (Kα.chart n).times) (htn : t ∈ (Kβ.chart n).times),
      |(P (some n)).flow.regularPartHeatKernel
          ((Kα.chart n).toSpaceTime (Kα.toCarrier n p, ⟨s, hsn⟩))
          ((Kβ.chart n).toSpaceTime (Kβ.toCarrier n q, ⟨t, htn⟩)) -
        (P none).flow.regularPartHeatKernel (Kα.lim.toSpaceTime (p, ⟨s, hs⟩))
          (Kβ.lim.toSpaceTime (q, ⟨t, ht⟩))| < ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp Kα.eventually_embedding
  have hNm : StrictMono (· + N : ℕ → ℕ) := fun _ _ h => Nat.add_lt_add_right h N
  have hsk : ∀ k, s ∈ (Kα.chart (k + N)).times := fun k => (hN (k + N) (Nat.le_add_left N k)).1 hs
  let xs : ∀ k, (P (some (k + N))).flow.SpaceTime := fun k =>
    (Kα.chart (k + N)).toSpaceTime (Kα.toCarrier (k + N) p, ⟨s, hsk k⟩)
  have hx := ((Kα.comp hNm).convergesIff_self p ⟨s, hs⟩ xs).mpr
    ⟨fun _ => (p, s), Eventually.of_forall fun k => ⟨hsk k, hs, rfl⟩, tendsto_const_nhds⟩
  have hK := ((Kβ.comp hNm).heatKernel_tendsto (hS.comp_strictMono hNm) _ xs J hx).1.tendsto_at
    (show (t, q) ∈ {z : ℝ × Kβ.lim.Carrier | z.1 ∈ interior Kβ.lim.times ∧
      z.1 < ((Kα.lim.toSpaceTime (p, ⟨s, hs⟩)).time : ℝ)} from ⟨hti, hts⟩)
  refine Filter.eventually_of_eventually_add N ?_
  filter_upwards [Metric.tendsto_nhds.mp hK ε hε] with k hk hsn htn
  simp only [pullFun, ConvergenceChart.comp_chart, ConvergenceChart.comp_toCarrier,
    ConvergenceChart.comp_lim, htn, ht, ↓reduceDIte, id, Real.dist_eq] at hk
  exact hk

/-- **Theorem 9.21(b), chartwise, on the regular part** (S-L9 probe l.410, with the domain
restricted for the route; P-A35's `the project notes`, §2): for atlas members `Kα`, `Kβ`, chart points
`x = Kα.lim(p, s)` and `y = Kβ.lim(q, t)` with `t < s` (V-9's sign, Claim 4(b)) and `t` a
relatively interior chart time of `Kβ` (`RegularChart.openTimes`: `Kβ.lim` witnesses
`y ∈ R^∞`, Definition 9.11), the heat kernels of the regular parts at the stage points
`(ψ_n x, ψ_n y)` converge to `K^∞(x, y)`. This is F0's `HeatKernelPairTendsto Kα Kβ` with
`t ∈ Kβ.lim.openTimes` in place of `t ∈ Kβ.lim.times`; under `hS` every such chart time of a
member with a point is in `openTimes` (review R-A35), so the two are equivalent. Under `hS` the
time `t` is interior to `I^∞` (left-open, and `t < s`), so it is interior to the chart times
(`RegularChart.mem_interior_times_of_mem_openTimes`) and
`heatKernel_pair_tendsto_of_mem_interior` applies. Label **C given** its hypotheses (atlas form
with F0's pointwise (b), V-9's sign; statement-level). -/
theorem ConvergenceChart.heatKernel_pair_tendsto {H : ℝ≥0} (hS : Setting P C J H)
    (Kα Kβ : ConvergenceChart P C J) :
    ∀ (p : Kα.lim.Carrier) (q : Kβ.lim.Carrier) (s t : ℝ) (hs : s ∈ Kα.lim.times)
      (ht : t ∈ Kβ.lim.openTimes), t < s → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∀ (hsn : s ∈ (Kα.chart n).times) (htn : t ∈ (Kβ.chart n).times),
          |(P (some n)).flow.regularPartHeatKernel
              ((Kα.chart n).toSpaceTime (Kα.toCarrier n p, ⟨s, hsn⟩))
              ((Kβ.chart n).toSpaceTime (Kβ.toCarrier n q, ⟨t, htn⟩)) -
            (P none).flow.regularPartHeatKernel (Kα.lim.toSpaceTime (p, ⟨s, hs⟩))
              (Kβ.lim.toSpaceTime (q, ⟨t, ht.1⟩))| < ε := by
  intro p q s t hs ht hts ε hε
  have heq : (P none).times = I none := (P none).subset.antisymm (hS.fullyDefined none)
  have htI : t ∈ I none := by
    rw [← heq]
    exact Kβ.lim.times_subset ht.1
  obtain ⟨a, ha, hat⟩ := hS.leftOpen none t htI
  have haP : a ∈ (P none).times := by
    rw [heq]
    exact ha
  have hti : t ∈ interior Kβ.lim.times :=
    Kβ.lim.mem_interior_times_of_mem_openTimes (hS.ordConnected_times none) haP
      (Kα.lim.times_subset hs) hat hts ht
  exact Kα.heatKernel_pair_tendsto_of_mem_interior hS Kβ p q hs ht.1 hti hts hε

/-- **F0's Theorem 9.21(b) for a second member with relatively open times**: if the chart times
of `Kβ` are relatively open in `I^∞` (`Kβ.lim.times ⊆ Kβ.lim.openTimes`), F0's predicate
`HeatKernelPairTendsto Kα Kβ` holds (S-L9 probe l.410 verbatim, for such members). Label **C
given** its hypotheses (as `heatKernel_pair_tendsto`; the relative openness is a hypothesis). -/
theorem ConvergenceChart.heatKernelPairTendsto_of_times_subset_openTimes {H : ℝ≥0}
    (hS : Setting P C J H) (Kα Kβ : ConvergenceChart P C J)
    (hβ : Kβ.lim.times ⊆ Kβ.lim.openTimes) : HeatKernelPairTendsto Kα Kβ :=
  fun p q s t hs ht hts ε hε => Kα.heatKernel_pair_tendsto hS Kβ p q s t hs (hβ ht) hts ε hε

/-- **F0's Theorem 9.21(b) for a second member with open times** (A2's members, opened by
`ConvergenceChart.restrict` at `T = interior K.lim.times`, review R-L9B A2; L7's members have the
times `Ioo D.lo D.hi`): if `Kβ.lim.times` is open, F0's predicate `HeatKernelPairTendsto Kα Kβ`
holds. Label **C given** its hypotheses (as `heatKernel_pair_tendsto`). -/
theorem ConvergenceChart.heatKernelPairTendsto_of_isOpen {H : ℝ≥0} (hS : Setting P C J H)
    (Kα Kβ : ConvergenceChart P C J) (hβ : IsOpen Kβ.lim.times) : HeatKernelPairTendsto Kα Kβ :=
  Kα.heatKernelPairTendsto_of_times_subset_openTimes hS Kβ fun _ ht =>
    ⟨ht, mem_nhdsWithin_of_mem_nhds (hβ.mem_nhds ht)⟩

end Bamler.MetricFlow.SmoothConvergence
