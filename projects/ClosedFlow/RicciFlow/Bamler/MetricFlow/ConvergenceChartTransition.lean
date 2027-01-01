/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq
import DifferentialGeometry.Geometry.Metric.Distance.Neighborhood

/-!
# Claim 9.21.1 for a pair of atlas members (lane item A3)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
the proof of Theorem 9.21 (`Thm_smooth_convergence`, arXiv v2 `synthflow31-arxiv-2.tex`), its
first claim (Claim 9.21.1, `Cl_psi_x1_psi_x2_smooth_conv`): the transitions
`(ψ^{x_2}_i)^{-1} ∘ ψ^{x_1}_i` between the local maps of Lemma 9.23 converge to the identity on
`U^{x_1} ∩ U^{x_2}`. In the owner's atlas form (`ConvergenceChart`, frozen in
`ConvergenceChart`) the statement is F0's `TransitionsTendstoId Kα Kβ`, the `C⁰` form per time
slice, uniform on a small Riemannian ball (as in scout S-924A's draft).

The plan is scout S-L9's (the project notes, probe l.398): from the fields only, by the
hereditary (c) of both members. The paper proves pointwise convergence from (c) and upgrades it
with the `C^m` bounds of (a); for the `C⁰` statement the uniformity on a ball comes instead from
(c) along subsequences, which gives convergence along every sequence of points `p'_k → p`. No
`Setting`, no (a) and no (f) are used.

## Main results

- `RicciFlow.Geometry.eventually_riemannianEDistOf_lt`,
  `RicciFlow.Geometry.tendsto_of_riemannianEDistOf_lt` (generic): the Riemannian distance of a
  smooth metric and the manifold topology have the same convergent sequences (Mathlib's
  `eventually_riemannianEDist_lt` (root namespace), DifferentialGeometry's
  `exists_riemannianBallOf_subset_of_mem_nhds`).
- `Filter.exists_pos_eventually_forall_of_forall_strictMono` (generic): a sequential criterion
  for "for some `δ > 0` and all large `n`, every point of the `δ`-ball is good".
- `ConvergenceChart.transitions_tendsto`: **Claim 9.21.1 for two atlas members**, S-L9's
  statement verbatim. If it failed, there would be stages `κ k` and points `x_k → p` without good
  `q', q''`. Along a shift `κ'` of `κ` past the stage from which both stage charts contain the
  limit chart times, (c) of `Kα` makes the stage points `ψ^α(x_k, t)` converge within the
  correspondence to `Kα.lim(p, t) = Kβ.lim(q, t)`, and (c) of `Kβ` writes them as
  `ψ^β(q'_k, t)` with `q'_k → q`. The limit points `Kα.lim(x_k, t)` enter the open image of
  `Kβ.lim`, with preimages `(q''_k, t) → (q, t)`. So `d_{g^β_t}(q'_k, q''_k) → 0`, a contradiction.

## Labels

`transitions_tendsto` is **C given** its hypotheses (two atlas members): Claim 9.21.1 in the
subsequential atlas form, per pair of members and in the `C⁰` form per slice, instead of
`C^∞_loc` convergence of the transitions of the exhaustion maps `ψ_i`; the ground is the atlas
form, statement-level. The generic lemmas are **P**.
-/

open Set Filter Topology
open DifferentialGeometry
open scoped Manifold ContDiff ENNReal

noncomputable section

universe u v

namespace RicciFlow.Geometry

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
open Bundle in
/-- **Points near `q` in the manifold topology are near `q` in the Riemannian distance** of a
smooth Riemannian metric `g` (Mathlib's root-level `eventually_riemannianEDist_lt`, for the
Riemannian bundle structure of `g`). Infrastructure (P). -/
theorem eventually_riemannianEDistOf_lt (g : SmoothRiemannianMetric (𝓡 n) M) (q : M)
    {c : ℝ≥0∞} (hc : 0 < c) : ∀ᶠ y in 𝓝 q, riemannianEDistOf (I := 𝓡 n) g q y < c := by
  let : RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  exact eventually_riemannianEDist_lt (𝓡 n) q hc

/-- **Points whose Riemannian distance to `p` tends to `0` tend to `p`** in the manifold
topology: Riemannian balls of small radius lie in every neighbourhood of `p`
(`exists_riemannianBallOf_subset_of_mem_nhds`). Infrastructure (P). -/
theorem tendsto_of_riemannianEDistOf_lt [T2Space M] (g : SmoothRiemannianMetric (𝓡 n) M)
    {p : M} {f : ℕ → M} {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hf : ∀ k, riemannianEDistOf (I := 𝓡 n) g p (f k) < ENNReal.ofReal (r k)) :
    Tendsto f atTop (𝓝 p) := by
  refine fun U hU => mem_map.mpr ?_
  obtain ⟨c, hc, hsub⟩ := exists_riemannianBallOf_subset_of_mem_nhds g p hU
  filter_upwards [hr.eventually (gt_mem_nhds hc)] with k hk
  exact hsub ((hf k).trans_le (ENNReal.ofReal_le_ofReal hk.le))

end RicciFlow.Geometry

namespace Filter

/-- **A sequential criterion for uniformity on small balls**: let `R r x` say that `x` lies in
the ball of radius `r`, and `Q n x` that `x` is good at stage `n`. If for every strictly
increasing `κ` and every sequence `x` with `x k` in the ball of radius `1 / (k + 1)` some `k`
has `Q (κ k) (x k)`, then for some `δ > 0` and all large `n` every point of the `δ`-ball is good
at stage `n`. Infrastructure (P). -/
theorem exists_pos_eventually_forall_of_forall_strictMono {α : Type*} (R : ℝ → α → Prop)
    (Q : ℕ → α → Prop)
    (h : ∀ κ : ℕ → ℕ, StrictMono κ → ∀ x : ℕ → α, (∀ k : ℕ, R (1 / ((k : ℝ) + 1)) (x k)) →
      ∃ k, Q (κ k) (x k)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ x, R δ x → Q n x := by
  by_contra hne
  have hfreq : ∀ k : ℕ, ∃ᶠ n in atTop, ∃ x, R (1 / ((k : ℝ) + 1)) x ∧ ¬ Q n x := by
    intro k
    have hk : ¬ ∀ᶠ n in atTop, ∀ x, R (1 / ((k : ℝ) + 1)) x → Q n x :=
      fun hev => hne ⟨_, by positivity, hev⟩
    refine (Filter.not_eventually.mp hk).mono fun n hn => ?_
    push Not at hn
    exact hn
  obtain ⟨κ, hκ, hκx⟩ := Filter.extraction_forall_of_frequently hfreq
  choose x hxR hxQ using hκx
  obtain ⟨k, hk⟩ := h κ hκ x hxR
  exact hxQ k hk

end Filter

namespace Bamler.MetricFlow.SmoothConvergence

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **Claim 9.21.1 for two atlas members** (S-L9 probe l.398, statement verbatim): where the
limit charts of `Kα` and `Kβ` meet at time `t`, the stage transitions tend to the limit
transition in `C⁰`, uniformly on a small `g^α_t`-ball (F0's `TransitionsTendstoId`). From the
fields only: the hereditary (c) of both members along a subsequence (`converges_iff`), the open
embedding of the limit chart of `Kβ` (`RegularChart.isOpenEmbedding_toSpaceTime`), and the
comparison of the Riemannian distances with the manifold topologies
(`RicciFlow.Geometry.eventually_riemannianEDistOf_lt`,
`RicciFlow.Geometry.tendsto_of_riemannianEDistOf_lt`), through the sequential criterion
`Filter.exists_pos_eventually_forall_of_forall_strictMono`. No `Setting`. Label **C given** its
hypotheses (Claim 9.21.1 in the subsequential atlas form, `C⁰` per slice; statement-level). -/
theorem ConvergenceChart.transitions_tendsto (Kα Kβ : ConvergenceChart P C J) :
    TransitionsTendstoId Kα Kβ := by
  intro p q t hα hβ hpq ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Kα.eventually_embedding.and Kβ.eventually_embedding)
  refine Filter.exists_pos_eventually_forall_of_forall_strictMono
    (fun r p' => riemannianEDistOf (I := 𝓡 Kα.lim.dim) (Kα.lim.metric t) p p' <
      ENNReal.ofReal r) _ fun κ hκ x hx => ?_
  -- shift past the stage `N`, so that every stage chart contains the limit chart times
  let κ' : ℕ → ℕ := fun k => κ (k + N)
  have hκ'm : StrictMono κ' := hκ.comp fun _ _ h => Nat.add_lt_add_right h N
  have hκN : ∀ k, N ≤ κ' k := fun k => (Nat.le_add_left N k).trans (hκ.id_le (k + N))
  have htα : ∀ k, t ∈ (Kα.chart (κ' k)).times := fun k => (hN _ (hκN k)).1.1 hα
  have hxp : Tendsto (fun k => x (k + N)) atTop (𝓝 p) :=
    (RicciFlow.Geometry.tendsto_of_riemannianEDistOf_lt (Kα.lim.metric t)
      tendsto_one_div_add_atTop_nhds_zero_nat hx).comp (tendsto_add_atTop_nat N)
  -- the stage points and their convergence within the correspondence, by (c) of `Kα`
  let xs : ∀ k, (P (some (κ' k))).flow.SpaceTime := fun k =>
    (Kα.chart (κ' k)).toSpaceTime (Kα.toCarrier (κ' k) (x (k + N)), ⟨t, htα k⟩)
  have hconv := (Kα.converges_iff κ' hκ'm p ⟨t, hα⟩ xs).mpr
    ⟨fun k => (x (k + N), t), Eventually.of_forall fun k => ⟨htα k, hα, rfl⟩,
      hxp.prodMk_nhds tendsto_const_nhds⟩
  rw [hpq] at hconv
  -- (c) of `Kβ`: the stage points in the stage charts of `Kβ`
  obtain ⟨q', hq'ev, hq'⟩ := (Kβ.converges_iff κ' hκ'm q ⟨t, hβ⟩ xs).mp hconv
  -- the limit points in the open image of `Kβ.lim`
  have hy : Tendsto (fun k => Kα.lim.toSpaceTime (x (k + N), ⟨t, hα⟩)) atTop
      (𝓝 (Kβ.lim.toSpaceTime (q, ⟨t, hβ⟩))) := by
    rw [← hpq]
    exact (Kα.lim.isOpenEmbedding_toSpaceTime.continuous.tendsto _).comp
      (hxp.prodMk_nhds tendsto_const_nhds)
  have hrange : ∀ᶠ k in atTop, Kα.lim.toSpaceTime (x (k + N), ⟨t, hα⟩) ∈
      range Kβ.lim.toSpaceTime :=
    hy.eventually (Kβ.lim.isOpen_range_toSpaceTime.mem_nhds ⟨_, rfl⟩)
  classical
  let w : ℕ → Kβ.lim.Carrier × Kβ.lim.times := fun k =>
    if h : Kα.lim.toSpaceTime (x (k + N), ⟨t, hα⟩) ∈ range Kβ.lim.toSpaceTime then h.choose
    else (q, ⟨t, hβ⟩)
  have hw : ∀ᶠ k in atTop,
      Kβ.lim.toSpaceTime (w k) = Kα.lim.toSpaceTime (x (k + N), ⟨t, hα⟩) :=
    hrange.mono fun k hk => by
      simp only [w, hk, ↓reduceDIte]
      exact hk.choose_spec
  have hwq : Tendsto w atTop (𝓝 (q, ⟨t, hβ⟩)) :=
    Kβ.lim.isOpenEmbedding_toSpaceTime.tendsto_nhds_iff.mpr
      (hy.congr' (hw.mono fun _ hk => hk.symm))
  -- the distances
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
  have hd1 := hq'.fst_nhds.eventually
    (RicciFlow.Geometry.eventually_riemannianEDistOf_lt (Kβ.lim.metric t) q hε2)
  have hd2 := hwq.fst_nhds.eventually
    (RicciFlow.Geometry.eventually_riemannianEDistOf_lt (Kβ.lim.metric t) q hε2)
  obtain ⟨k, ⟨hqk, -, hqeq⟩, hwk, hk1, hk2⟩ := (hq'ev.and (hw.and (hd1.and hd2))).exists
  refine ⟨k + N, (q' k).1, (w k).1, htα k, ?_⟩
  have htq : (q' k).2 = t := by
    simpa only [xs, RegularChart.toSpaceTime_time] using congrArg (fun z => (z.time : ℝ)) hqeq
  have htw : (w k).2 = ⟨t, hβ⟩ := Subtype.ext (by
    simpa only [RegularChart.toSpaceTime_time] using congrArg (fun z => (z.time : ℝ)) hwk)
  have hβk : t ∈ (Kβ.chart (κ' k)).times := htq ▸ hqk
  refine ⟨hβk, ?_, ?_, ?_⟩
  · exact hqeq.symm.trans (congrArg
      (fun u : (Kβ.chart (κ' k)).times => (Kβ.chart (κ' k)).toSpaceTime (Kβ.toCarrier (κ' k)
        (q' k).1, u))
      (Subtype.ext htq : (⟨(q' k).2, hqk⟩ : (Kβ.chart (κ' k)).times) = ⟨t, hβk⟩))
  · exact hwk.symm.trans (congrArg Kβ.lim.toSpaceTime (Prod.ext rfl htw))
  · calc riemannianEDistOf (I := 𝓡 Kβ.lim.dim) (Kβ.lim.metric t) (q' k).1 (w k).1
        ≤ riemannianEDistOf (I := 𝓡 Kβ.lim.dim) (Kβ.lim.metric t) (q' k).1 q +
            riemannianEDistOf (I := 𝓡 Kβ.lim.dim) (Kβ.lim.metric t) q (w k).1 :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
          rw [riemannianEDistOf_comm]
          exact ENNReal.add_lt_add hk1 hk2
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

end Bamler.MetricFlow.SmoothConvergence
