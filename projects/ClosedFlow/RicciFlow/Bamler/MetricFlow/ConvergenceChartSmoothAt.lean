/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDomainBounded

/-!
# Definition 9.20 at one point from atlas members along every subsequence

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Definition 9.20 and Theorem 9.21, used in the `r_*(α)` clause of Lemma 9.23 (TeX l.5465–5476).
The `r_*(α)` lane, checkpoint RS-E (Air).

The convergence is smooth at a point `z` of `X^∞` below a time of `I^∞` once, along a further
subsequence of every subsequence, `z` is a chart point of an atlas member of Theorem 9.21 whose
stage charts have the bounds of Definition 9.20 at one scale `ρ` near the coordinates of `z`.
The scale must be fixed before the subsequence, because the volume clause of Definition 9.20 is
not monotone in the scale. This is the pointwise form of the lead's
`UniformBoundedChartAt.forall_subseq_clauses` together with
`isSmoothAt_of_forall_subseq_eventually`. The points converging within the correspondence to `z`
come from Theorem 6.19 (`Setting.exists_pointConvergesWithin_extend`). They are stage chart
points of the members by placement (`ConvergenceChart.exists_coords_of_pointConvergesWithin`),
and lane G2's `regularClauses_of_bounds` turns the chart bounds into the clauses of
Definition 9.20 there.

## Main results

- `isSmoothAt_of_forall_subseq_member`: the statement above.

## Labels

`isSmoothAt_of_forall_subseq_member` is **P**.
-/

open Set Filter MeasureTheory Topology
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence

attribute [local instance] borelOf

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **Definition 9.20 at one point from members along every subsequence, at one scale**: if `z`
lies below a time of `I^∞` and, along a further subsequence `ns` of every subsequence `σ`, `z` is
a chart point `φ_∞(p, t)` of an atlas member `K` over `σ ∘ ns` whose stage charts have the bounds
of Definition 9.20 at one scale `ρ` (independent of `σ`) eventually near `(p, t)`, then the
convergence is smooth at `z`. The points `d` only seed Theorem 6.19's extension. -/
theorem isSmoothAt_of_forall_subseq_member {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P) (z : (P none).flow.SpaceTime)
    (hbelow : ¬ IsGreatest (I none) (z.time : ℝ)) (d : ∀ n : ℕ, (P (some n)).flow.SpaceTime)
    {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∃ K : ConvergenceChart (fun o => P (o.map (σ ∘ ns))) (C.reindex (Option.map (σ ∘ ns))) J,
        ∃ (p : K.lim.Carrier) (t : K.lim.times), K.lim.toSpaceTime (p, t) = z ∧
          ∃ α : ℝ, 0 < α ∧ ∀ᶠ y in 𝓝 (p, (t : ℝ)) ×ˢ (atTop : Filter ℕ),
            ((K.chart y.2).toChartFlow (K.toCarrier y.2 y.1.1) y.1.2).Bounds ρ α ∧
              Icc (y.1.2 - ρ ^ 2) (y.1.2 + ρ ^ 2) ⊆ (K.chart y.2).openTimes) :
    IsSmoothAt C J hI hIn hcompat z := by
  obtain ⟨x, hxz⟩ := hS.exists_pointConvergesWithin_extend z d
  refine isSmoothAt_of_forall_subseq_eventually hbelow x hxz (half_pos hρ) fun σ hσ => ?_
  obtain ⟨ns, hns, K, p, t, hpt, α, hα, hev⟩ := h σ hσ
  have hκ : StrictMono (σ ∘ ns) := hσ.comp hns
  subst hpt
  have hxκ :=
    (pointConvergesWithin_congr (extend_comp (σ ∘ ns) (K.lim.toSpaceTime (p, t)) x) J).mp
      (hxz.comp_strictMono hκ)
  obtain ⟨q, hqev, hq⟩ := K.exists_coords_of_pointConvergesWithin p t _ hxκ
  have hall : ∀ᶠ k in atTop, (x (σ (ns k)) ∈ (P (some (σ (ns k)))).flow.regularPart ∧
      RegularUnscathed hI hIn hcompat (some (σ (ns k))) (x (σ (ns k))) (ρ / 2) ∧
      RegularCurvatureBound hI hIn hcompat (some (σ (ns k))) (x (σ (ns k))) (ρ / 2)) ∧
      ENNReal.ofReal α ≤
        regularBallVolume hI hIn hcompat (some (σ (ns k))) (x (σ (ns k))) (ρ / 2) := by
    filter_upwards [hqev, (hq.prodMk tendsto_id).eventually hev] with k hk hbk
    obtain ⟨hks, -, hxk⟩ := hk
    have hG := regularClauses_of_bounds hI hIn hcompat (K.chart k) (K.toCarrier k (q k).1) hks
      hρ hbk.1 hbk.2
    rw [hxk] at hG
    exact ⟨⟨hG.1, hG.2.1, hG.2.2.1⟩, hG.2.2.2⟩
  refine ⟨ns, hns, hall.mono fun k hk => hk.1, ?_⟩
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.2 hα)
    (le_liminf_of_le (by isBoundedDefault) (hall.mono fun k hk => hk.2))

end Bamler.MetricFlow.SmoothConvergence

end
