/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitVanishingB8
import RicciFlow.Bamler.MetricFlow.ParabolicLimitStageIdentification
import RicciFlow.Bamler.MetricFlow.ParabolicLimitVanishingExamples

/-!
# Examples for `b8_core` (Theorem 9.24(b) at one stage)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, §9.4,
Theorem 9.24(b), TeX `synthflow31-arxiv-2.tex` l.6209–6213, proof l.6275–6287. Theorem 9.24,
lane 1 (`b8_core`).

- **Contract check.** `b8_core` is restated verbatim from S-924D's probe (`S924DProbe.lean`
  l.587–615, with its `open` lines, `borelOf` and variable block; `thm924` consumes this text)
  and proved by the library theorem. A silent `run_cmd` compares the elaborated types with `==`
  and with `Expr.equal` (every binder name and annotation), and the universe parameters, and
  throws on any difference. Negative control: `b8_core` and B8.1 have different types.
- **`thm924`'s call shape** (probe l.711–717): the SI bridge's bundle on `St.reindex (θ ∘ κ)`
  feeds `b8_core` at that stage, with `hSt.reindex`.
- **Non-vacuity.** Under the hypotheses of `ParabolicStage.exists_isOfLocalFlowLimit`, with
  `D' ≤ 0`, every hypothesis of `b8_core` holds jointly: the empty bundle of
  `ParabolicLimitVanishingExamples`, and `hB6` over the empty slice ball. Not exercised: `D' > 0`.
  There a nonempty ball with vanishing density needs a singular limit flow, and the library has
  none (as for B8.1).

Labels: examples only.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

universe u v

namespace Bamler.MetricFlow.SmoothConvergence.B8CoreContract

open RicciFlow.Geometry

attribute [local instance] borelOf

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
  {D Tm Tp a b r : ℝ}

/-- **The frozen `b8_core`** (S-924D probe l.587, verbatim), proved by the library's `b8_core`;
the `run_cmd` below compares the two types. -/
private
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
          ((xInf.time : ℝ) + Tstar) (fun z => vt z.1)) :=
  _root_.Bamler.MetricFlow.SmoothConvergence.b8_core hS St hSt xInf h hbase ha' ha'0 hT0 hTb
    hguard X hB6

end Bamler.MetricFlow.SmoothConvergence.B8CoreContract

open Lean in
run_cmd do
  let env ← getEnv
  let get (n : Name) : Elab.Command.CommandElabM ConstantInfo := do
    let some c := env.find? n | throwError "contract check: {n} is missing"
    return c
  let ns := `Bamler.MetricFlow.SmoothConvergence
  let lib ← get (ns ++ `b8_core)
  let fr ← get (mkPrivateName env (ns ++ `B8CoreContract ++ `b8_core))
  unless lib.type == fr.type do
    throwError "contract check: the type of {lib.name} differs from the frozen text"
  unless lib.type.equal fr.type do
    throwError "contract check: a binder name or annotation of {lib.name} differs (Expr.equal)"
  unless lib.levelParams == fr.levelParams do
    throwError "contract check: the universe parameters of {lib.name} differ"
  let neg ← get (ns ++ `supTendstoZero_of_stage_extension)
  unless lib.type != neg.type do
    throwError "contract check: negative control failed (b8_core has B8.1's type)"

namespace Bamler.MetricFlow.SmoothConvergence

open RicciFlow.Geometry VanishingExamples

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **`thm924`'s call shape** (S-924D probe l.711–717): the SI bridge's bundle on
`St.reindex (θ ∘ κ)` feeds `b8_core` at that stage, with `hSt.reindex (hθ.comp hκ)`; shown for
the kernel clause. -/
example {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
    {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
    {D Tm Tp a b r : ℝ} {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) (hSt : St.IsOfLocalFlowLimit)
    {xInf : (P none).flow.SpaceTime}
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    (hx : xInf ∈ (P none).flow.regularPart) {θ : ℕ → ℕ} (hθ : StrictMono θ)
    {D' a' Tstar : ℝ} (hD' : 0 < D') (hD'r : D' < r) (ha : a ≤ a') (ha'0 : a' < 0)
    (hT0 : 0 < Tstar) (hTb : Tstar < b)
    (hbot : ∃ s ∈ I none, s ≤ (xInf.time : ℝ) + a')
    (hguard : ∃ s ∈ I none, (xInf.time : ℝ) + Tstar < s)
    (hU : (regularSpacetime hI hIn hcompat none).IsOpenUnscathed ⟨xInf, hx⟩ D' (-a') Tstar)
    (hR : Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, hx⟩
        D' (-a') Tstar ⊆
      smoothSet (P := fun o => P (o.map (St.sub ∘ θ))) (C.reindex (Option.map (St.sub ∘ θ))) J
        (fun o => hI (o.map (St.sub ∘ θ))) (fun o => hIn (o.map (St.sub ∘ θ)))
        (fun o => hcompat (o.map (St.sub ∘ θ))))
    (hB6 : (regularSpacetime hI hIn hcompat none).SupTendstoZero
      ((regularSpacetime hI hIn hcompat none).sliceBall ⟨xInf, hx⟩ D') ((xInf.time : ℝ) + Tstar)
      (fun z => nonterminalDensity (hI none) (P none).conjugate z.1))
    (xt : (P none).flow.SpaceTime) (hxt : (xInf.time : ℝ) + Tstar < (xt.time : ℝ)) :
    (regularSpacetime hI hIn hcompat none).SupTendstoZero
      ((regularSpacetime hI hIn hcompat none).sliceBall ⟨xInf, hx⟩ D')
      ((xInf.time : ℝ) + Tstar) (fun z => (P none).flow.regularPartHeatKernel xt z.1) := by
  have hbase : Tendsto (fun n => ((xs n).time : ℝ)) atTop (𝓝 (xInf.time : ℝ)) :=
    ((MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  obtain ⟨sg, hsg, hTsg⟩ := hguard
  obtain ⟨κ, hκ, ⟨X⟩⟩ := exists_stageIdentification hS St hconv hx hθ hD' hD'r ha ha'0 hT0
    hTb.le hbot ⟨sg, hsg, hTsg.le⟩ hU hR
  exact (b8_core hS _ (hSt.reindex (hθ.comp hκ)) xInf hx hbase ha ha'0 hT0 hTb
    ⟨sg, hsg, hTsg⟩ X hB6).1 xt hxt

/-- **Non-vacuity of `b8_core`'s hypotheses** (TeX l.6275–6287), given the hypotheses of
`ParabolicStage.exists_isOfLocalFlowLimit` with the guard `t(x_∞) + b < s ∈ I^∞`: a stage built
from a local flow limit, `a' = a`, `T* = b / 2`, `D' ≤ 0`, the empty bundle and `hB6` over the
empty slice ball satisfy every hypothesis of `b8_core` jointly, and it applies. -/
example {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P)
    (xInf : (P none).flow.SpaceTime) (xs : ∀ n, (P (some n)).flow.SpaceTime)
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    {D Tm Tp Cc c a b r : ℝ} (hD : 0 < D) (hc : 0 < c)
    (hP : ∀ᶠ n in atTop, ∃ h : xs n ∈ (P (some n)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc ∧
      ENNReal.ofReal c ≤ regularBallVolume hI hIn hcompat (some n) (xs n) D)
    (hTm : -Tm < a) (ha0 : a < 0) (hb0 : 0 < b) (hTp : b < Tp)
    (ha : ∃ s ∈ I none, s < (xInf.time : ℝ) + a) (hb : ∃ s ∈ I none, (xInf.time : ℝ) + b < s)
    (hr : 0 < r) (hrD : r < D) (h : xInf ∈ (P none).flow.regularPart) {D' : ℝ} (hD' : D' ≤ 0)
    (xt : (P none).flow.SpaceTime) (hxt : (xInf.time : ℝ) + b / 2 < (xt.time : ℝ)) :
    (regularSpacetime hI hIn hcompat none).SupTendstoZero
      ((regularSpacetime hI hIn hcompat none).sliceBall ⟨xInf, h⟩ D')
      ((xInf.time : ℝ) + b / 2) (fun z => (P none).flow.regularPartHeatKernel xt z.1) := by
  obtain ⟨St, hSt⟩ := ParabolicStage.exists_isOfLocalFlowLimit hS hI hIn hcompat xInf xs hconv
    hD hc hP hTm ha0 hb0 hTp ha hb hr hrD
  have hbase : Tendsto (fun n => ((xs n).time : ℝ)) atTop (𝓝 (xInf.time : ℝ)) :=
    ((MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  obtain ⟨s, hs, hbs⟩ := hb
  exact (b8_core hS St hSt xInf h hbase le_rfl ha0 (half_pos hb0) (half_lt_self hb0)
    ⟨s, hs, by linarith⟩ (emptyStageIdentification C J St xInf h a (b / 2) hD')
    (RicciFlowSpacetime.supTendstoZero_sliceBall_of_nonpos _ hD' _ _)).1 xt hxt

end Bamler.MetricFlow.SmoothConvergence
