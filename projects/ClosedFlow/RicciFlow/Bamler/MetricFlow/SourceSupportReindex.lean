/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SourceSupportPairConvergence
import RicciFlow.Bamler.MetricFlow.PointConvergenceSubsequence
/-! # Canonical support projection after reindexing
Point convergence in the canonical source-support correspondence is equivalent
to convergence of the projected original points after ANY index map. The same
ambient spaces, embeddings and retained times are used on both sides.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow.Correspondence
private theorem support_reindex_iff
    {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A : Set ℝ}
    (C : Correspondence.{u, v} F A) (μ : ∀ k, (F (some k)).ConjugateHeatFlow)
    (κ : ℕ → ℕ) (T : ∀ o, I (Option.map κ o)) (xInf : (F none).Slice (T none))
    (x : ∀ k, (MetricFlowPair.ofConjugateHeatFlowSupport (μ (κ k))).flow.Slice (T (some k)))
    (J : Set ℝ) :
    ((C.restrictSourceSupport μ).reindex (Option.map κ)).PointConvergesWithin T
      (fun o => match o with | none => xInf | some k => x k) J ↔
    (C.reindex (Option.map κ)).PointConvergesWithin T
      (fun o => match o with | none => xInf | some k => (x k).val) J := by
  have hh := (C.reindex (Option.map κ)).restrictSourceSupport_pointConvergesWithin_iff
    (fun k => μ (κ k)) T xInf x J
  constructor
  · intro h
    apply hh.mp
    exact ⟨h.1, fun a b hab => h.2 a b hab⟩
  · intro h
    have h' := hh.mpr h
    exact ⟨h'.1, fun a b hab => h'.2 a b hab⟩

private theorem pointTransportReindex
    {I : Option ℕ → Set ℝ} {F G : ∀ o, MetricFlow.{u} (I o)} {A J : Set ℝ}
    (he : F = G) (C : Correspondence.{u, v} F A) (κ : ℕ → ℕ)
    (T : ∀ o, I (Option.map κ o)) (x : ∀ o, (F (Option.map κ o)).Slice (T o)) :
    ((cast (congrArg (fun F => Correspondence.{u, v} F A) he) C).reindex
      (Option.map κ)).PointConvergesWithin T
      (cast (congrArg (fun F => ∀ o, (F (Option.map κ o)).Slice (T o)) he) x) J ↔
      (C.reindex (Option.map κ)).PointConvergesWithin T x J := by
  cases he
  rfl

/-- Canonical source-support projection preserves and reflects point convergence
under any reindex map, for every retained set of times. -/
theorem sourceSupport_reindex_pointConvergesWithin_iff_of_heq
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf)
    {D : ℕ → Set ℝ} (F : ∀ k, MetricFlow.{u} (D k))
    (μ : ∀ k, (F k).ConjugateHeatFlow) {A : Set ℝ} :
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf D
    let P : ∀ o, MetricFlowPair.{u} (domains o) := fun o => match o with
      | none => Pinf
      | some k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let full : ∀ o, MetricFlow.{u} (P o).times := fun o => match o with
      | none => Pinf.flow
      | some k => F k
    ∀ (C : Correspondence.{u, v} full A)
      (C0 : Correspondence.{u, v} (fun o => (P o).flow) A),
      HEq C0 (C.restrictSourceSupport μ) →
      ∀ (κ : ℕ → ℕ) (T : ∀ o, (P (Option.map κ o)).times)
        (xInf : Pinf.flow.Slice (T none))
        (x : ∀ k, (P (some (κ k))).flow.Slice (T (some k))) (J : Set ℝ),
        (C0.reindex (Option.map κ)).PointConvergesWithin T
          (fun o => match o with | none => xInf | some k => x k) J ↔
        (C.reindex (Option.map κ)).PointConvergesWithin T
          (fun o => match o with | none => xInf | some k => (x k).val) J := by
  intro domains P full C C0 hC0 κ T xInf x J
  let G : ∀ o, MetricFlow.{u} (P o).times := fun o => match o with
    | none => full none
    | some k => (MetricFlowPair.ofConjugateHeatFlowSupport (μ k)).flow
  have he : G = (fun o => (P o).flow) := by
    funext o
    cases o <;> rfl
  let C' : Correspondence.{u, v} (fun o => (P o).flow) A :=
    cast (congrArg (fun F => Correspondence.{u, v} F A) he) (C.restrictSourceSupport μ)
  have hc : C' = C0 := eq_of_heq ((cast_heq _ _).trans hC0.symm)
  let z : ∀ o, (G (Option.map κ o)).Slice (T o) := fun o => match o with
    | none => xInf | some k => x k
  let w : ∀ o, (P (Option.map κ o)).flow.Slice (T o) := fun o => match o with
    | none => xInf | some k => x k
  have hw : (cast (congrArg (fun F => ∀ o, (F (Option.map κ o)).Slice (T o)) he) z) = w := by
    apply eq_of_heq
    apply (cast_heq (congrArg (fun F => ∀ o, (F (Option.map κ o)).Slice (T o)) he) z).trans
    apply Function.hfunext
    · rfl
    · intro o o' hoo
      cases hoo
      cases o <;> rfl
  have hh := pointTransportReindex (J := J) he (C.restrictSourceSupport μ) κ T z
  change (C'.reindex (Option.map κ)).PointConvergesWithin T
    (cast (congrArg (fun F => ∀ o, (F (Option.map κ o)).Slice (T o)) he) z) J ↔ _ at hh
  rw [hc, hw] at hh
  exact hh.trans (support_reindex_iff C μ κ T xInf x J)
end Bamler.MetricFlow.Correspondence
