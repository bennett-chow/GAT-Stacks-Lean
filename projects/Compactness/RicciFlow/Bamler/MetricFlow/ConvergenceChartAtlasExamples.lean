/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartAtlas
import RicciFlow.Bamler.MetricFlow.Lemma923ChartExportExamples

/-!
# Examples for Theorem 9.21 in atlas form (atlas lane A2, A2-Ex)

Consumers of `ConvergenceChartAtlas` (Bamler, *Compactness theory of the space of super Ricci
flows*, Inventiones 2023, Section 9.4, Theorem 9.21, arXiv v2 `synthflow31-arxiv-2.tex`
l.5430–5455, its proof l.6018–6186). Checkpoint A2-Ex of atlas lane A2 (plan on the related development, comment
project review; the lead's decisions, review notes).

- **Contract check.** Scout S-L9's frozen `thm921_atlas` (`project notes
  S-L9Probe.lean` l.418–434 on the project notes) is restated in a namespace of
  its own, with the probe's `open` lines, its `borelOf` instance and its variable block, verbatim
  except for one line break (probe l.425 has 101 characters) and the modifier `private` on a line
  of its own, and proved by the library's `thm921_atlas`. A `run_cmd` then compares the two
  elaborated types as `Expr`s (`==`, which ignores binder names), their universe parameters, and
  the names (without macro scopes) and binder annotations of their outer binders. It throws an
  error on any difference and is silent otherwise. Controls: the core `thm921_atlas_of_domain`
  has a different type (negative), and its variant `thm921_atlas_of_domain_all` has the same type
  as the core (positive). Auxiliary `_proof_i` constants would carry the name of their
  declaration, so `==` excludes them.
- `point_atlas_nonempty` (P, non-vacuity): for the constant one-point sequence (`pointPair`,
  `x_∞ = basePoint`, the witness `pointWitness` of Definition 9.20), the atlas of the headline
  `thm921_atlas_of_setting` along the identity has a member through `x_∞`, and its pair and member
  clauses hold.
- A consumer check: every point of `R*` below the top lies in the image of a member of the
  headline's atlas.

Labels: P. No K, no definition.
-/

open Set

open scoped NNReal

universe u v

/-! ## Contract check: scout S-L9's frozen text -/

namespace Bamler.MetricFlow.SmoothConvergence.AtlasContract

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal

attribute [local instance] borelOf

variable {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
  (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A) (J : Set ℝ)

variable {P C J}

/-- **Scout S-L9's frozen `thm921_atlas`** (probe l.418–434, verbatim except for one line break),
proved by the library's `thm921_atlas`; the `run_cmd` below compares the two types. The
modifier `private` stands on its own line, so that the probe's lines are kept. -/
private
theorem thm921_atlas {H : ℝ≥0} (hS : Setting P C J H) (hI : ∀ o, (P o).times.OrdConnected)
    (hIn : ∀ o, (P o).times.Nontrivial) (hcompat : RegularPartsCompatible P)
    (huni : ∀ x ∈ smoothSet C J hI hIn hcompat, (∃ s ∈ I none, (x.time : ℝ) < s) →
      UniformChartAt P C J x)
    (hdom : Lemma923DomainCorrected.{u, v}) :
    ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∃ (ι : Type) (_ : Countable ι)
        (K : ι → ConvergenceChart (fun o => P (o.map (σ ∘ ns)))
          (C.reindex (Option.map (σ ∘ ns))) J),
        (⋃ α, range (K α).lim.toSpaceTime) =
          smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s} ∧
        LocallyFinite (fun α => (Subtype.val :
          ↥(smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s}) → _) ⁻¹'
            range (K α).lim.toSpaceTime) ∧
        (∀ α β, TransitionsTendstoId (K α) (K β)) ∧
        (∀ α β, HeatKernelPairTendsto (K α) (K β)) ∧
        (∀ α, TimewiseTendsto (K α)) :=
  _root_.Bamler.MetricFlow.SmoothConvergence.thm921_atlas hS hI hIn hcompat huni hdom

end Bamler.MetricFlow.SmoothConvergence.AtlasContract

open Lean in
run_cmd do
  let env ← getEnv
  let some lib := env.find? ``Bamler.MetricFlow.SmoothConvergence.thm921_atlas
    | throwError "contract check: the library's thm921_atlas is missing"
  let some sl9 := env.find? ``Bamler.MetricFlow.SmoothConvergence.AtlasContract.thm921_atlas
    | throwError "contract check: the restatement is missing"
  let some core := env.find? ``Bamler.MetricFlow.SmoothConvergence.thm921_atlas_of_domain
    | throwError "contract check: thm921_atlas_of_domain is missing"
  let some all := env.find? ``Bamler.MetricFlow.SmoothConvergence.thm921_atlas_of_domain_all
    | throwError "contract check: thm921_atlas_of_domain_all is missing"
  let outer (e : Expr) : Array (Name × BinderInfo) := Id.run do
    let mut e := e
    let mut acc : Array (Name × BinderInfo) := #[]
    for _ in [0:64] do
      match e with
      | .forallE n _ b bi =>
        acc := acc.push (n.eraseMacroScopes, bi)
        e := b
      | _ => break
    return acc
  unless lib.type == sl9.type do
    throwError "contract check: the type of thm921_atlas differs from S-L9's frozen text"
  unless lib.levelParams == sl9.levelParams do
    throwError "contract check: the universe parameters differ"
  unless outer lib.type == outer sl9.type do
    throwError "contract check: the outer binder names or annotations differ"
  unless core.type != sl9.type do
    throwError "contract check: negative control failed (the core has the frozen type)"
  unless core.type == all.type do
    throwError "contract check: positive control failed (the core and its variant differ)"

/-! ## Non-vacuity and a consumer check -/

namespace Bamler.MetricFlow.SmoothConvergence.AtlasExamples

open Lemma923Map.Examples ChartExportExamples

/-- **Non-vacuity of the headline**: for the constant one-point sequence (`pointPair_setting`,
`x_∞ = basePoint`, smooth by the witness `pointWitness`, `point_isSmoothAt`), the atlas of
`thm921_atlas_of_setting` along the identity is countable, satisfies Claim 9.21.1,
Theorem 9.21(b) and (d), and has a member whose limit chart passes through `x_∞`. -/
theorem point_atlas_nonempty : ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ (ι : Type) (_ : Countable ι)
    (K : ι → ConvergenceChart (fun _ : Option ℕ => pointPair)
      (pointCorrespondence.reindex (Option.map ns)) univ),
    (∀ α β, TransitionsTendstoId (K α) (K β)) ∧ (∀ α β, HeatKernelPairTendsto (K α) (K β)) ∧
      (∀ α, TimewiseTendsto (K α)) ∧ ∃ α, basePoint ∈ range (K α).lim.toSpaceTime := by
  obtain ⟨ns, hns, ι, hι, K, hU, -, htr, hhk, htw⟩ := thm921_atlas_of_setting pointPair_setting
    (fun _ => ordConnected_univ) (fun _ => nontrivial_univ)
    pointPair_setting.regularPartsCompatible' id strictMono_id
  have hb : basePoint ∈ ⋃ α, range (K α).lim.toSpaceTime := by
    rw [hU]
    exact ⟨point_isSmoothAt, 1, mem_univ _, by norm_num⟩
  exact ⟨ns, hns, ι, hι, K, htr, hhk, htw, mem_iUnion.1 hb⟩

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **Consumer check**: along a further subsequence of every subsequence, every point of `R*`
below a time of `I^∞` lies in the image of a member of the headline's atlas. -/
example {H : ℝ≥0} (hS : Setting P C J H) (hI : ∀ o, (P o).times.OrdConnected)
    (hIn : ∀ o, (P o).times.Nontrivial) (hcompat : RegularPartsCompatible P) (σ : ℕ → ℕ)
    (hσ : StrictMono σ) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ (ι : Type) (_ : Countable ι)
      (K : ι → ConvergenceChart (fun o => P (o.map (σ ∘ ns)))
        (C.reindex (Option.map (σ ∘ ns))) J),
      ∀ x ∈ smoothSet C J hI hIn hcompat, (∃ s ∈ I none, (x.time : ℝ) < s) →
        ∃ α, x ∈ range (K α).lim.toSpaceTime := by
  obtain ⟨ns, hns, ι, hι, K, hU, -⟩ := thm921_atlas_of_setting hS hI hIn hcompat σ hσ
  refine ⟨ns, hns, ι, hι, K, fun x hx hlt => mem_iUnion.1 ?_⟩
  rw [hU]
  exact ⟨hx, hlt⟩

end Bamler.MetricFlow.SmoothConvergence.AtlasExamples
