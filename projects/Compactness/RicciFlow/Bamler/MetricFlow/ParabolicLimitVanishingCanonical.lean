/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDensity
import RicciFlow.Bamler.MetricFlow.ChartRealizationProofPaper
import RicciFlow.Bamler.Spacetime.OpenParabolic

/-!
# The `v^∞` clause from the canonical density

Lane B8 of Theorem 9.24 (Bamler, *Compactness theory of the space of super Ricci flows*,
`Thm_conv_parab_nbhd`, arXiv v2 `synthflow31-arxiv-2.tex`), piece B8.v, planned by scout S-924B
(§2, B8) and refined by S-924C (§2, probe l.368). Part (b) (TeX l.6209–6212) asserts
`sup_{B(x_∞, D')(t)} v^∞ → 0` as `t ↗ t(x_∞) + T*` (V-9's corrected time). B6 supplies it for
the canonical density `nonterminalDensity`; this file passes it to every chart density of the
distinguished flow before `T₀`.

## Main result

- `supTendstoZero_of_isChartDensityBefore_of_nonterminal`. Label P.

## Deviation from S-924C

The probe's binder `hx : t(x) < T₀` is not used and is dropped (`#lint unusedArguments`): every
chart time through a regular point is a relatively open chart time
(`RegularChart.mem_openTimes_of_isRegularPoint`), whatever the time of `x`.
-/

open Set Filter MeasureTheory Topology
open scoped NNReal ENNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence

universe u v

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P}

/-- **B8.v: the `v^∞` clause for every chart density of the distinguished flow** (Theorem
9.24(b), the third assertion, TeX l.6209–6212, with the density `v^∞` of l.6266–6268; V-9's
corrected time `t ↗ t(x_∞) + T*`, here `T₀`; scout S-924B §2, B8; S-924C's statement, probe
l.368, without `hx`). If `sup_{B(x, D')(t)} v^∞ → 0` as `t ↗ T₀` for the canonical density
`v^∞ = nonterminalDensity` (B6's output), and `T₀` precedes a time of `I^∞`, then the same holds
for every chart density `vInf` of the distinguished conjugate flow before `T₀`. Route: a point
`z` of `B(x, D')(t)` is `φ(q)` for a regular chart `φ`, at a relatively open chart time
(`RegularChart.mem_openTimes_of_isRegularPoint`); `max(vInf, 0)` is a nonnegative chart density
before `T₀`, so it equals `v^∞` there (`eq_nonterminalDensity_of_isChartDensityBefore`), and
`vInf ≤ max(vInf, 0)`. Label P. -/
theorem supTendstoZero_of_isChartDensityBefore_of_nonterminal {H : ℝ≥0} (hS : Setting P C J H)
    (x : (P none).flow.regularPart) (D' T₀ : ℝ)
    (hT₀ : ∃ s ∈ I none, T₀ < s)
    (hB6 : (regularSpacetime hI hIn hcompat none).SupTendstoZero
      ((regularSpacetime hI hIn hcompat none).sliceBall x D') T₀
      (fun z => nonterminalDensity (hI none) (P none).conjugate z.1))
    (vInf : (P none).flow.SpaceTime → ℝ)
    (hv : IsChartDensityBefore (P none).flow T₀
      ((P none).conjugate.restrict (P none).flow inter_subset_left) vInf) :
    (regularSpacetime hI hIn hcompat none).SupTendstoZero
      ((regularSpacetime hI hIn hcompat none).sliceBall x D') T₀ (fun z => vInf z.1) := by
  have hadm : ∀ tm, IsGreatest (P none).times tm → T₀ ≤ tm := by
    obtain ⟨s, hs, hTs⟩ := hT₀
    exact fun tm htm => (hTs.trans_le (htm.2 (hS.fullyDefined none hs))).le
  have hmax : IsChartDensityBefore (P none).flow T₀
      ((P none).conjugate.restrict (P none).flow inter_subset_left)
      (fun z => max (vInf z) 0) := by
    intro φ s hs hs₀
    obtain ⟨hc, hm⟩ := hv φ s hs hs₀
    refine ⟨hc.max continuous_const, hm.trans ?_⟩
    congr 1
    funext y
    dsimp only
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero]
    exact (max_eq_left zero_le).symm
  intro ε hε
  obtain ⟨δ, hδ, hB⟩ := hB6 ε hε
  refine ⟨δ, hδ, fun t ht y hy z hz => ?_⟩
  obtain ⟨φ, -, q, hq⟩ : (P none).flow.IsRegularPoint z.1 := z.2
  have hqt : (q.2 : ℝ) = t :=
    (congrArg (fun w : (P none).flow.SpaceTime => (w.time : ℝ)) hq).trans hz.time_eq
  have hop := φ.mem_openTimes_of_isRegularPoint q (hq ▸ z.2)
  have heq := eq_nonterminalDensity_of_isChartDensityBefore (hI none) (P none).conjugate hadm _
    (fun _ => le_max_right _ _) hmax φ hop (hqt ▸ ht.2) q.1
  calc vInf z.1 ≤ max (vInf z.1) 0 := le_max_left _ _
    _ = nonterminalDensity (hI none) (P none).conjugate z.1 := by rw [← hq]; exact heq
    _ < ε := hB t ht y hy z hz

end Bamler.MetricFlow.SmoothConvergence

end
