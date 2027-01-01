/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Topology.MetricSpace.ChainAmalgamation

/-!
# Countable chains of arbitrary metric spaces in one complete ambient

This file proves the case `N = ∞` of journal Lemma 2.12 ("Combining isometric
embeddings") of Bamler, *Compactness theory of the space of Super Ricci flows*
(Invent. Math. 233, 2023, p. 1132; arXiv label `Lem_combining_embeddings`) for
arbitrary metric spaces, following the source proof: successive binary gluing
`Z₀ → Z₁ → ⋯`, then the metric inductive limit, then its completion. No
separability, completeness or nonemptiness hypothesis is imposed, and every
overlap may be empty.

The source ambient `Z_{k,k+1}` is `Z k`, the overlap `X_{k+1}` is `X k`, and
`φ_{k+1,+}`, `φ_{k+1,-}` are `plus k : X k → Z k` and `minus k : X k → Z (k + 1)`.
With the corrected indices (see `RicciFlow.Topology.MetricSpace.ChainAmalgamation`)
the conclusion reads `φ k = ψ k ∘ plus k` and `φ k = ψ (k + 1) ∘ minus k`.

## Main results

* `Metric.exists_complete_sequential_amalgam`: the nonseparable generalization
  of `Metric.exists_complete_separable_sequential_amalgam`.
* `Metric.exists_complete_countable_chain_amalgam`: journal Lemma 2.12, `N = ∞`.
* `Metric.exists_complete_separable_countable_chain_amalgam`: the separable
  specialization, recovered from the general theorem by separable restriction. The
  statement of `Metric.exists_complete_separable_sequential_amalgam` is recovered from it
  in a closing `example`.
-/

open Set Function TopologicalSpace

universe u v

namespace Metric

/-- A stage of the successive gluing: a metric space receiving the current
ambient isometrically. -/
private structure ChainStage (E : Type u) [MetricSpace E] where
  /-- The carrier of the stage. -/
  Space : Type u
  /-- The metric of the stage. -/
  metric : MetricSpace Space
  /-- The embedding of the current ambient. -/
  embed : E → Space
  /-- The embedding of the current ambient is an isometry. -/
  isometry_embed : Isometry embed

attribute [local instance] ChainStage.metric

/-- One gluing step: the next stage, the isometric map from the previous stage,
and the identification of the two images of the overlap. -/
private structure ChainStep {X Y : Type u} {O : Type v} [MetricSpace X] [MetricSpace Y]
    [MetricSpace O] (A : ChainStage X) (f : O → X) (g : O → Y) where
  /-- The next stage, receiving the next ambient. -/
  next : ChainStage Y
  /-- The map from the previous stage. -/
  map : A.Space → next.Space
  /-- The map from the previous stage is an isometry. -/
  isometry_map : Isometry map
  /-- The two images of the overlap agree. -/
  commute : map ∘ A.embed ∘ f = next.embed ∘ g

/-- A gluing step produced by the binary amalgamation `Metric.exists_amalgam`. -/
private noncomputable def chainStep {X Y : Type u} {O : Type v} [MetricSpace X]
    [MetricSpace Y] [MetricSpace O] (A : ChainStage X) {f : O → X} {g : O → Y}
    (hf : Isometry f) (hg : Isometry g) : ChainStep A f g :=
  Classical.choice (by
    obtain ⟨W, mW, i, j, hi, hj, hij⟩ := exists_amalgam (A.isometry_embed.comp hf) hg
    exact ⟨{ next := ⟨W, mW, j, hj⟩, map := i, isometry_map := hi, commute := hij }⟩)

/-- The tower of stages obtained by successive binary gluing. -/
private noncomputable def chainStages (E : ℕ → Type u) (O : ℕ → Type v)
    [∀ n, MetricSpace (E n)] [∀ n, MetricSpace (O n)]
    (f : ∀ n, O n → E n) (g : ∀ n, O n → E (n + 1))
    (hf : ∀ n, Isometry (f n)) (hg : ∀ n, Isometry (g n)) :
    (n : ℕ) → ChainStage (E n)
  | 0 => ⟨E 0, inferInstance, id, isometry_id⟩
  | n + 1 => (chainStep (chainStages E O f g hf hg n) (hf n) (hg n)).next

/-- **Countable amalgamation of arbitrary metric spaces.** A countable chain of
arbitrary metric spaces, with adjacent overlaps specified by isometric
embeddings (possibly empty), embeds into one complete metric space in the
universe of the ambients. All embeddings commute on the prescribed overlaps. The
target is the completion of the inductive limit of successive binary gluings. -/
theorem exists_complete_sequential_amalgam
    (E : ℕ → Type u) (O : ℕ → Type v)
    [∀ n, MetricSpace (E n)] [∀ n, MetricSpace (O n)]
    (f : ∀ n, O n → E n) (g : ∀ n, O n → E (n + 1))
    (hf : ∀ n, Isometry (f n)) (hg : ∀ n, Isometry (g n)) :
    ∃ (Z : Type u) (_ : MetricSpace Z) (_ : CompleteSpace Z)
      (i : ∀ n, E n → Z), (∀ n, Isometry (i n)) ∧
        ∀ n, i n ∘ f n = i (n + 1) ∘ g n := by
  let stages := chainStages E O f g hf hg
  let k : ∀ n, (stages n).Space → (stages (n + 1)).Space := fun n =>
    (chainStep (stages n) (hf n) (hg n)).map
  have hk : ∀ n : ℕ, Isometry (k n) := fun n =>
    (chainStep (stages n) (hf n) (hg n)).isometry_map
  let A := InductiveLimit hk
  let Z := UniformSpace.Completion A
  let i : ∀ n, E n → Z := fun n =>
    UniformSpace.Completion.coe' ∘ toInductiveLimit hk n ∘ (stages n).embed
  refine ⟨Z, inferInstance, inferInstance, i, fun n => ?_, fun n => ?_⟩
  · exact UniformSpace.Completion.coe_isometry.comp
      ((toInductiveLimit_isometry hk n).comp (stages n).isometry_embed)
  · funext o
    have hstep := congrFun (chainStep (stages n) (hf n) (hg n)).commute o
    have hlim := congrFun (toInductiveLimit_commute hk n) ((stages n).embed (f n o))
    exact congrArg (fun a : A => (a : Z))
      (hlim.symm.trans (congrArg (toInductiveLimit hk (n + 1)) hstep))

/-- **Journal Lemma 2.12 for `N = ∞` (corrected indices).** Arbitrary metric
spaces `Z k` (the source `Z_{k,k+1}`, `k : ℕ`) whose consecutive members share
isometrically embedded overlaps `X k` (the source `X_{k+1}`, possibly empty)
embed into ONE complete metric space `W`, chosen before all indices. Every entire
ambient `Z k` embeds by an isometry `ψ k`, every overlap by an isometry `φ k`,
and `φ k = ψ k ∘ plus k = ψ (k + 1) ∘ minus k`. -/
theorem exists_complete_countable_chain_amalgam
    (Z : ℕ → Type u) (X : ℕ → Type v) [∀ k, MetricSpace (Z k)] [∀ k, MetricSpace (X k)]
    (plus : ∀ k, X k → Z k) (minus : ∀ k, X k → Z (k + 1))
    (hplus : ∀ k, Isometry (plus k)) (hminus : ∀ k, Isometry (minus k)) :
    ∃ (W : Type u) (_ : MetricSpace W) (_ : CompleteSpace W)
      (ψ : ∀ k, Z k → W) (φ : ∀ k, X k → W),
      (∀ k, Isometry (ψ k)) ∧ (∀ k, Isometry (φ k)) ∧
      (∀ k, φ k = ψ k ∘ plus k) ∧ ∀ k, φ k = ψ (k + 1) ∘ minus k := by
  obtain ⟨W, _, _, ψ, hψ, hcomm⟩ :=
    exists_complete_sequential_amalgam Z X plus minus hplus hminus
  exact ⟨W, inferInstance, inferInstance, ψ, fun k => ψ k ∘ plus k, hψ,
    fun k => (hψ k).comp (hplus k), fun _ => rfl, hcomm⟩

/-- **Separable specialization of the countable chain lemma.** If every ambient is
separable, the common complete target of
`exists_complete_countable_chain_amalgam` can moreover be chosen separable. -/
theorem exists_complete_separable_countable_chain_amalgam
    (Z : ℕ → Type u) (X : ℕ → Type v) [∀ k, MetricSpace (Z k)] [∀ k, MetricSpace (X k)]
    [∀ k, SeparableSpace (Z k)]
    (plus : ∀ k, X k → Z k) (minus : ∀ k, X k → Z (k + 1))
    (hplus : ∀ k, Isometry (plus k)) (hminus : ∀ k, Isometry (minus k)) :
    ∃ (W : Type u) (_ : MetricSpace W) (_ : CompleteSpace W) (_ : SeparableSpace W)
      (ψ : ∀ k, Z k → W) (φ : ∀ k, X k → W),
      (∀ k, Isometry (ψ k)) ∧ (∀ k, Isometry (φ k)) ∧
      (∀ k, φ k = ψ k ∘ plus k) ∧ ∀ k, φ k = ψ (k + 1) ∘ minus k := by
  obtain ⟨W, _, _, ψ, φ, hψ, -, hp, hm⟩ :=
    exists_complete_countable_chain_amalgam Z X plus minus hplus hminus
  obtain ⟨S, _, hC, hS, e, ψ', he, hψ', heψ⟩ := exists_complete_separable_restriction Z ψ hψ
  refine ⟨S, inferInstance, hC, hS, ψ', fun k => ψ' k ∘ plus k, hψ',
    fun k => (hψ' k).comp (hplus k), fun _ => rfl, fun k => ?_⟩
  funext x
  apply he.injective
  have h₁ := congrFun (heψ k) (plus k x)
  have h₂ := congrFun (heψ (k + 1)) (minus k x)
  have h₃ := congrFun ((hp k).symm.trans (hm k)) x
  simp only [comp_apply] at h₁ h₂ h₃ ⊢
  rw [h₁, h₂, h₃]

/- The statement of the existing `Metric.exists_complete_separable_sequential_amalgam` is a
specialization of the general nonseparable chain lemma, by separable restriction. -/
example
    (E : ℕ → Type u) (O : ℕ → Type v)
    [∀ n, MetricSpace (E n)] [∀ n, MetricSpace (O n)]
    [∀ n, SeparableSpace (E n)]
    (f : ∀ n, O n → E n) (g : ∀ n, O n → E (n + 1))
    (hf : ∀ n, Isometry (f n)) (hg : ∀ n, Isometry (g n)) :
    ∃ (Z : Type u) (_ : MetricSpace Z) (_ : CompleteSpace Z) (_ : SeparableSpace Z)
      (i : ∀ n, E n → Z), (∀ n, Isometry (i n)) ∧
        ∀ n, i n ∘ f n = i (n + 1) ∘ g n := by
  obtain ⟨Z, mZ, cZ, sZ, ψ, φ, hψ, -, hp, hm⟩ :=
    exists_complete_separable_countable_chain_amalgam E O f g hf hg
  exact ⟨Z, mZ, cZ, sZ, ψ, hψ, fun n => (hp n).symm.trans (hm n)⟩

end Metric
