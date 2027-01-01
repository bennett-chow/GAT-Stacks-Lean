/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitExtension

/-!
# Examples for B6-4 (Theorem 9.24, lane B6: `T*`, the headline and B6.S)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, §9.4,
Theorem 9.24, TeX `synthflow31-arxiv-2.tex` l.6197–6273. Lane B6, checkpoint B6-4.

- **Contract check.** The headline `exists_unscathedTime` and B6.S `exists_stage_gt_unscathedTime`
  are restated verbatim from S-924D's probe (`S924DProbe.lean` l.246 and l.300, with its `open`
  lines, `borelOf` and variable block; P-B7 freezes this text), each proved by the library
  theorem. A silent `run_cmd` compares the elaborated types with `==` and with `Expr.equal` (every
  binder name and annotation, R-AIR24 A1) and the universe parameters, and throws on any
  difference. Negative control: the two frozen texts have different types.
- **`thm924`'s `T*`.** `T* := unscathedTime` witnesses the frozen `thm924`'s
  `∃ Tstar ∈ Ioc 0 Tp` with the unscathed and curvature clauses. Labels: examples only.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

universe u v

namespace Bamler.MetricFlow.SmoothConvergence.UnscathedTimeContract

open RicciFlow.Geometry

attribute [local instance] borelOf

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
  {D Tm Tp a b r : ℝ}

/-- **The frozen headline** (S-924D probe l.246, verbatim), proved by the library's
`exists_unscathedTime`; the `run_cmd` below compares the two types. -/
private
theorem exists_unscathedTime {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P)
    (xInf : (P none).flow.SpaceTime) (xs : ∀ n, (P (some n)).flow.SpaceTime)
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    (htop : ∃ s ∈ I none, (xInf.time : ℝ) < s)
    (D Tm Tp Cc c : ℝ) (hD : 0 < D) (hTm : 0 < Tm) (hTp : 0 < Tp) (hc : 0 < c)
    (hP : ∀ᶠ n in atTop, ∃ h : xs n ∈ (P (some n)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc ∧
      ENNReal.ofReal c ≤ regularBallVolume hI hIn hcompat (some n) (xs n) D) :
    ∃ h : xInf ∈ (P none).flow.regularPart,
      xInf ∈ smoothSet C J hI hIn hcompat ∧
      0 < (regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, h⟩ D Tm Tp ≤ Tp ∧
      (∀ tm, IsGreatest (P none).times tm →
        (xInf.time : ℝ) + (regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, h⟩ D Tm Tp ≤
          tm) ∧
      (regularSpacetime hI hIn hcompat none).IsOpenUnscathed ⟨xInf, h⟩ D Tm
        ((regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, h⟩ D Tm Tp) ∧
      (regularSpacetime hI hIn hcompat none).RmBoundedOn
        ((regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, h⟩ D Tm
          ((regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, h⟩ D Tm Tp)) Cc ∧
      -- (U), B7's input (S-924D, route A)
      (∀ z ∈ Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, h⟩ D
          Tm ((regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, h⟩ D Tm Tp),
        ∃ α : ℝ, 0 < α ∧ ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
          ∃ wit : Witness (P := fun o => P (o.map (σ ∘ ψ))) (C.reindex (Option.map (σ ∘ ψ))) J
            (fun o => hI (o.map (σ ∘ ψ))) (fun o => hIn (o.map (σ ∘ ψ)))
            (fun o => hcompat (o.map (σ ∘ ψ))) z,
            α ≤ wit.scale ∧ wit.scale ≤ α⁻¹ ∧
            ENNReal.ofReal α ≤ liminf (fun n => regularBallVolume (P := fun o => P (o.map (σ ∘ ψ)))
              (fun o => hI (o.map (σ ∘ ψ))) (fun o => hIn (o.map (σ ∘ ψ)))
              (fun o => hcompat (o.map (σ ∘ ψ))) (some n) (wit.point n) wit.scale) atTop ∧
            ∀ᶠ n in atTop, α ≤ nonterminalDensity (hI ((some n).map (σ ∘ ψ)))
              (P ((some n).map (σ ∘ ψ))).conjugate (wit.point n)) ∧
      ((regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, h⟩ D Tm Tp < Tp →
        (∃ s ∈ I none, (xInf.time : ℝ) +
          (regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, h⟩ D Tm Tp < s) →
        -- (a)
        (∀ z ∈ (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, h⟩ D Tm
            ((regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, h⟩ D Tm Tp),
          (xInf.time : ℝ) + (regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, h⟩ D Tm Tp
            ∉ (regularSpacetime hI hIn hcompat none).survivalTimes z) ∧
        -- `sup v^∞ → 0` for the canonical density (B8.1's and B8.v's `hB6`)
        ∀ D' < D, (regularSpacetime hI hIn hcompat none).SupTendstoZero
          ((regularSpacetime hI hIn hcompat none).sliceBall ⟨xInf, h⟩ D')
          ((xInf.time : ℝ) + (regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, h⟩ D Tm Tp)
          (fun z => nonterminalDensity (hI none) (P none).conjugate z.1)) :=
  _root_.Bamler.MetricFlow.SmoothConvergence.exists_unscathedTime hS hI hIn hcompat xInf xs hconv
    htop D Tm Tp Cc c hD hTm hTp hc hP

/-- **The frozen B6.S** (S-924D probe l.300, verbatim), proved by the library's
`exists_stage_gt_unscathedTime`; the `run_cmd` below compares the two types. -/
private
theorem exists_stage_gt_unscathedTime {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P)
    (xInf : (P none).flow.SpaceTime) (xs : ∀ n, (P (some n)).flow.SpaceTime)
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    (D Tm Tp Cc c : ℝ) (hD : 0 < D) (hTm : 0 < Tm) (hTp : 0 < Tp) (hc : 0 < c)
    (hP : ∀ᶠ n in atTop, ∃ h : xs n ∈ (P (some n)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc ∧
      ENNReal.ofReal c ≤ regularBallVolume hI hIn hcompat (some n) (xs n) D)
    (hx : xInf ∈ (P none).flow.regularPart)
    (hlt : (regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, hx⟩ D Tm Tp < Tp)
    (hguard : ∃ s ∈ I none, (xInf.time : ℝ) +
      (regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, hx⟩ D Tm Tp < s)
    {D' a' : ℝ} (hD' : D' < D) (ha'm : -Tm < a') (ha'0 : a' < 0)
    (ha' : ∃ s ∈ I none, s < (xInf.time : ℝ) + a') :
    ∃ a b r : ℝ, a < a' ∧
      (regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, hx⟩ D Tm Tp < b ∧
      D' < r ∧ ∃ St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r, St.IsOfLocalFlowLimit ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : ℝ × St.domain → ℝ,
        ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 St.dim)) 𝓘(ℝ, ℝ) ∞ v (Ioo a b ×ˢ univ) ∧
        (∀ κ : ℕ → ℕ, StrictMono κ → CInfLocConvergesOn (n := St.dim) (Ioo a b ×ˢ univ)
          (fun k z => pullFun (St.chart (φ (κ k))) (St.toCarrier (φ (κ k)))
            (nonterminalDensity (hI (some (St.sub (φ (κ k)))))
              (P (some (St.sub (φ (κ k))))).conjugate)
            (((xs (St.sub (φ (κ k)))).time : ℝ) + z.1, z.2)) v) ∧
        ∃ r' : ℝ, D' < r' ∧ r' < r ∧
        (∀ σ ∈ Ioo a b,
          (regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, hx⟩ D Tm Tp ≤ σ →
          ∀ y ∈ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r', v (σ, y) = 0) ∧
        ∀ D₁ ∈ Ioo D' r', ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
          (regularSpacetime hI hIn hcompat none).IsOpenUnscathed ⟨xInf, hx⟩ D₁ (-a')
            ((regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, hx⟩ D Tm Tp) ∧
          Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, hx⟩ D₁
              (-a') ((regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, hx⟩ D Tm Tp) ⊆
            smoothSet (P := fun o => P (o.map (St.sub ∘ φ ∘ ψ)))
              (C.reindex (Option.map (St.sub ∘ φ ∘ ψ))) J (fun o => hI (o.map (St.sub ∘ φ ∘ ψ)))
              (fun o => hIn (o.map (St.sub ∘ φ ∘ ψ)))
              (fun o => hcompat (o.map (St.sub ∘ φ ∘ ψ))) :=
  _root_.Bamler.MetricFlow.SmoothConvergence.exists_stage_gt_unscathedTime hS hI hIn hcompat xInf
    xs hconv D Tm Tp Cc c hD hTm hTp hc hP hx hlt hguard hD' ha'm ha'0 ha'

end Bamler.MetricFlow.SmoothConvergence.UnscathedTimeContract

open Lean in
run_cmd do
  let env ← getEnv
  let get (n : Name) : Elab.Command.CommandElabM ConstantInfo := do
    let some c := env.find? n | throwError "contract check: {n} is missing"
    return c
  let ns := `Bamler.MetricFlow.SmoothConvergence
  let libH ← get (ns ++ `exists_unscathedTime)
  let libS ← get (ns ++ `exists_stage_gt_unscathedTime)
  let frH ← get (mkPrivateName env (ns ++ `UnscathedTimeContract ++ `exists_unscathedTime))
  let frS ← get (mkPrivateName env (ns ++ `UnscathedTimeContract ++ `exists_stage_gt_unscathedTime))
  for (lib, fr) in [(libH, frH), (libS, frS)] do
    unless lib.type == fr.type do
      throwError "contract check: the type of {lib.name} differs from the frozen text"
    unless lib.type.equal fr.type do
      throwError "contract check: a binder name or annotation of {lib.name} differs (Expr.equal)"
    unless lib.levelParams == fr.levelParams do
      throwError "contract check: the universe parameters of {lib.name} differ"
  unless libH.type != libS.type do
    throwError "contract check: negative control failed (the headline has B6.S's type)"

/-! ## `T* := unscathedTime` witnesses the frozen `thm924`'s `T*` -/

namespace Bamler.MetricFlow.SmoothConvergence

open RicciFlow.Geometry

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- `thm924`'s `∃ Tstar ∈ Ioc 0 Tp` clauses (S-924B probe l.151), `Tstar := unscathedTime`. -/
example {H : ℝ≥0} (hS : Setting P C J H) (hI : ∀ o, (P o).times.OrdConnected)
    (hIn : ∀ o, (P o).times.Nontrivial) (hcompat : RegularPartsCompatible P)
    (xInf : (P none).flow.SpaceTime) (xs : ∀ n, (P (some n)).flow.SpaceTime)
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    (htop : ∃ s ∈ I none, (xInf.time : ℝ) < s)
    (D Tm Tp Cc c : ℝ) (hD : 0 < D) (hTm : 0 < Tm) (hTp : 0 < Tp) (hc : 0 < c)
    (hP : ∀ᶠ n in atTop, ∃ h : xs n ∈ (P (some n)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc ∧
      ENNReal.ofReal c ≤ regularBallVolume hI hIn hcompat (some n) (xs n) D) :
    xInf ∈ smoothSet C J hI hIn hcompat ∧ ∃ h : xInf ∈ (P none).flow.regularPart,
      ∃ Tstar ∈ Ioc 0 Tp,
        (regularSpacetime hI hIn hcompat none).IsOpenUnscathed ⟨xInf, h⟩ D Tm Tstar ∧
        (regularSpacetime hI hIn hcompat none).RmBoundedOn
          ((regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, h⟩ D Tm Tstar) Cc := by
  obtain ⟨h, hR, hpos, hle, -, hU, hRm, -⟩ :=
    exists_unscathedTime hS hI hIn hcompat xInf xs hconv htop D Tm Tp Cc c hD hTm hTp hc hP
  exact ⟨hR, h, _, ⟨hpos, hle⟩, hU, hRm⟩

end Bamler.MetricFlow.SmoothConvergence
