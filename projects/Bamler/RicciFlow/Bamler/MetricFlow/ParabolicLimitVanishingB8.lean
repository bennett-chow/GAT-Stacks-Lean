/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitConjugateGeneral
import RicciFlow.Bamler.MetricFlow.ParabolicLimitConjugateKernel
import RicciFlow.Bamler.MetricFlow.ParabolicLimitConjugateChart
import RicciFlow.Bamler.MetricFlow.ParabolicLimitVanishingCanonical
import RicciFlow.Bamler.MetricFlow.ParabolicLimitVanishingCore

/-!
# Theorem 9.24(b) at one stage: the core `b8_core` of lane B8

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, §9.4, Theorem
9.24(b) (`Thm_conv_parab_nbhd`, TeX `synthflow31-arxiv-2.tex` l.6209–6213) and its proof,
l.6275–6287, with Claim 9.24.1(c) (l.6249, proof l.6257–6262). Theorem 9.24, lane 1 (`b8_core`,
the B8 step on the critical path to `thm924`). Planned by scout S-924D (§3; probe
`S924DProbe.lean` l.580–638), which restates S-924C's statement with the IC-128 and IC-130 names.

## Main results

- `b8_core`: let `St` be a stage built from a local flow limit with `a ≤ a' < 0 < T* < b`, with
  base times `t_n → t(x_∞)` and a time of `I^∞` after `t(x_∞) + T*`. Let B8's bundle
  `StageIdentification` live on `St`, and let B6's `hB6` hold: `sup v^∞ → 0` on
  `B(x_∞, D')(t)` as `t ↗ t(x_∞) + T*`. Then the three clauses of the frozen `thm924`'s (b) hold
  at `D'`. Each says `sup → 0` on `B(x_∞, D')(t)` as `t ↗ t(x_∞) + T*`, for:
  - the heat kernel `K(x̃, ·)`, for every `x̃` later than `t(x_∞) + T*`;
  - every chart density `v^∞` of the distinguished flow `μ^∞`;
  - every chart density `ṽ` of a conjugate flow `μ̃` before `t* > t(x_∞) + T*`.

## Route (S-924D §3)

- `K`: B4c.3 (`ParabolicStage.exists_kernel_extension`) at `b' ∈ (T*, b]` with
  `t(x_∞) + b' < t(x̃)` (`exists_between_param`). Then B8.1
  (`supTendstoZero_of_stage_extension`) with `μ̃ = kernelFlowFrom`, `t* = t(x̃)` and
  `t₁ = t(x_∞) + b'`.
- `v^∞`: B8.v (`supTendstoZero_of_isChartDensityBefore_of_nonterminal`).
- `ṽ`: `max(ṽ, 0)` is again a chart density (B4c.0a, `IsChartDensityBefore.max_zero`). B4c-G
  (`ParabolicStage.exists_conjugate_extension`) extends it on `(a, b')`, where
  `t(x_∞) + b' < min(s, t*)`. B8.1 bounds it, and `ṽ ≤ max(ṽ, 0)`
  (`RicciFlowSpacetime.SupTendstoZero.mono_fun`).

In both B8.1 steps, B8.1's hypothesis `hwχ` is `IdentifiesWith` read through the bundle
(`ParabolicStage.IdentifiesWith.eqOn_stageIdentification`). By review R-B4C's advisory A3, `St`
is the SI stage `St₀.reindex (θ ∘ κ)`. So B4c.3, B4c-G and the bundle live on one stage, and no
transport is needed.

## Corrections and labels

V-9 (the project notes, Claim 2, item (b)): the limits are taken as
`t ↗ t(x_∞) + T*`, with `t* > t(x_∞) + T*`, as in the frozen `thm924`.

Label **P**: S-924D's statement, proved as stated. The bundle and `hB6` are hypotheses, supplied
by the SI bridge and by B6's headline. The C of B4c.3 and B4c-G (their `χ`-free form) is a
statement-level ground of those statements, not of this one. No C, no D, no K.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

universe u v

namespace Bamler.MetricFlow.SmoothConvergence

open RicciFlow.Geometry

attribute [local instance] borelOf

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
  {D Tm Tp a b r : ℝ}

/-- **`b8_core`: Theorem 9.24(b) at one stage and one radius** (TeX l.6209–6213, proof
l.6275–6287; scout S-924D §3, probe l.587, statement frozen). Let `St` be a stage built from a
local flow limit with `a ≤ a' < 0 < T* < b`, base times `t_n → t(x_∞)` and a time of `I^∞` after
`t(x_∞) + T*`. Let `X` be B8's bundle on `St`, and let `hB6` be B6's `sup v^∞ → 0`. Then
`sup → 0` on `B(x_∞, D')(t)` as `t ↗ t(x_∞) + T*` for the heat kernels `K(x̃, ·)`, `x̃` after
`t(x_∞) + T*`, for the chart densities of `μ^∞`, and for every chart density `ṽ` of a conjugate
flow before `t* > t(x_∞) + T*`: the three clauses of the frozen `thm924`'s (b). Route: B4c.3,
then B8.1; B8.v; B4c-G on `max(ṽ, 0)`, then B8.1 and `ṽ ≤ max(ṽ, 0)`. V-9 (Claim 2, item
(b)): the corrected times. Label P. -/
theorem b8_core {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) (hSt : St.IsOfLocalFlowLimit)
    (xInf : (P none).flow.SpaceTime) (h : xInf ∈ (P none).flow.regularPart)
    (hbase : Tendsto (fun n => ((xs n).time : ℝ)) atTop (𝓝 (xInf.time : ℝ)))
    {D' a' Tstar : ℝ} (ha' : a ≤ a') (ha'0 : a' < 0) (hT0 : 0 < Tstar) (hTb : Tstar < b)
    (hguard : ∃ s ∈ I none, (xInf.time : ℝ) + Tstar < s)
    (X : StageIdentification C J St xInf h D' a' Tstar)
    (hB6 : (regularSpacetime hI hIn hcompat none).SupTendstoZero
      ((regularSpacetime hI hIn hcompat none).sliceBall ⟨xInf, h⟩ D') ((xInf.time : ℝ) + Tstar)
      (fun z => nonterminalDensity (hI none) (P none).conjugate z.1)) :
    (∀ xt : (P none).flow.SpaceTime, (xInf.time : ℝ) + Tstar < (xt.time : ℝ) →
      (regularSpacetime hI hIn hcompat none).SupTendstoZero
        ((regularSpacetime hI hIn hcompat none).sliceBall ⟨xInf, h⟩ D')
        ((xInf.time : ℝ) + Tstar)
        (fun z => (P none).flow.regularPartHeatKernel xt z.1)) ∧
    (∀ vInf : (P none).flow.SpaceTime → ℝ,
      IsChartDensityBefore (P none).flow ((xInf.time : ℝ) + Tstar)
        ((P none).conjugate.restrict (P none).flow inter_subset_left) vInf →
      (regularSpacetime hI hIn hcompat none).SupTendstoZero
        ((regularSpacetime hI hIn hcompat none).sliceBall ⟨xInf, h⟩ D')
        ((xInf.time : ℝ) + Tstar) (fun z => vInf z.1)) ∧
    (∀ tstar : ℝ, (xInf.time : ℝ) + Tstar < tstar →
      ∀ (μ : ((P none).flow.restrict
          (inter_subset_left : (P none).times ∩ Iio tstar ⊆ (P none).times)).ConjugateHeatFlow)
        (vt : (P none).flow.SpaceTime → ℝ),
        IsChartDensityBefore (P none).flow tstar μ vt →
        (regularSpacetime hI hIn hcompat none).SupTendstoZero
          ((regularSpacetime hI hIn hcompat none).sliceBall ⟨xInf, h⟩ D')
          ((xInf.time : ℝ) + Tstar) (fun z => vt z.1)) := by
  have hIl : ∀ t ∈ (P none).times, ∃ s ∈ (P none).times, s < t := by
    rw [hS.times_eq none]; exact hS.leftOpen none
  have hord : (P none).times.OrdConnected := hS.ordConnected_times none
  have hx0 : (xInf.time : ℝ) ∈ (P none).times := xInf.time.2
  obtain ⟨s, hs, hTs⟩ := hguard
  have hsP : s ∈ (P none).times := by rw [hS.times_eq none]; exact hs
  refine ⟨fun xt hxt => ?_, fun vInf hv =>
    supTendstoZero_of_isChartDensityBefore_of_nonterminal hS ⟨xInf, h⟩ D' _ ⟨s, hs, hTs⟩ hB6
      vInf hv, fun tstar htstar μ vt hvt => ?_⟩
  · -- `K`: B4c.3 at `b' ∈ (T*, b]`, `t(x_∞) + b' < t(x̃)`; B8.1 with `μ̃ = kernelFlowFrom`
    obtain ⟨b', hTb', hb'b, hb'x⟩ := exists_between_param hTb hxt
    obtain ⟨w, hw, hwI⟩ :=
      ParabolicStage.exists_kernel_extension hS St hSt xInf hbase hb'b xt hb'x
    exact supTendstoZero_of_stage_extension hS St xInf h ha' ha'0 hT0 hTb' hb'b X hB6 xt.time
      hxt ⟨_, hord.out hx0 xt.time.2 ⟨by linarith, hb'x.le⟩, by linarith, hb'x⟩ _ _
      (isChartDensityBefore_regularPartHeatKernel hord hIl xt) w hw.1.continuousOn
      (hwI.eqOn_stageIdentification X ha' hTb' hb'b)
  · -- `ṽ`: B4c-G on `max(ṽ, 0)`, `t(x_∞) + b' < min(s, t*)`; B8.1; `ṽ ≤ max(ṽ, 0)`
    obtain ⟨b', hTb', hb'b, hb'x⟩ := exists_between_param hTb (lt_min hTs htstar)
    have hvt' := hvt.max_zero
    obtain ⟨w, hw, hwI⟩ := ParabolicStage.exists_conjugate_extension hS St hSt xInf hbase hb'b
      ⟨s, hs, hb'x.trans_le (min_le_left _ _)⟩ tstar (hb'x.trans_le (min_le_right _ _)) μ _
      (fun _ => le_max_right _ _) hvt'
    exact RicciFlowSpacetime.SupTendstoZero.mono_fun (fun _ => le_max_left _ _)
      (supTendstoZero_of_stage_extension hS St xInf h ha' ha'0 hT0 hTb' hb'b X hB6 tstar htstar
        ⟨_, hord.out hx0 hsP ⟨by linarith, (hb'x.trans_le (min_le_left _ _)).le⟩, by linarith,
          hb'x.trans_le (min_le_right _ _)⟩ μ _ hvt' w hw.1.continuousOn
        (hwI.eqOn_stageIdentification X ha' hTb' hb'b))

end Bamler.MetricFlow.SmoothConvergence
