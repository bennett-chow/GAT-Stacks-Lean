/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportDistance
import RicciFlow.Bamler.MetricFlow.PairConvergenceCompact
/-! # The canonical correspondence of source-support pairs
The actual source-support restriction preserves times and point convergence.
Compact-window distances between the original conjugate measures produce actual
compact pair convergence, with the same retained set and canonical inclusion.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal Topology
universe u v
namespace Bamler.MetricFlow.Correspondence
private theorem pointTransport {I : Option ℕ → Set ℝ} {F G : ∀ o, MetricFlow.{u} (I o)}
    {A J : Set ℝ} (he : F = G) (C : Correspondence.{u, v} F A)
    (T : ∀ o, I o) (x : ∀ o, (F o).Slice (T o)) :
    (cast (congrArg (fun F => Correspondence.{u, v} F A) he) C).PointConvergesWithin T
      (cast (congrArg (fun F => ∀ o, (F o).Slice (T o)) he) x) J ↔
      C.PointConvergesWithin T x J := by
  cases he
  rfl

private theorem timesTransport {I : Option ℕ → Set ℝ} {F G : ∀ o, MetricFlow.{u} (I o)}
    {A : Set ℝ} (he : F = G) (C : Correspondence.{u, v} F A) :
    (cast (congrArg (fun F => Correspondence.{u, v} F A) he) C).times = C.times := by
  cases he
  rfl

private theorem windowDistanceTransport {I : Option ℕ → Set ℝ}
    {F G : ∀ o, MetricFlow.{u} (I o)} {A W J : Set ℝ}
    (he : F = G) (C : Correspondence.{u, v} F A)
    (ν : ∀ o, (F o).ConjugateHeatFlow) (k : ℕ) :
    ((cast (congrArg (fun F => Correspondence.{u, v} F A) he) C).restrictTime
      (inter_subset_left : A ∩ W ⊆ A)).fDistanceWithin (some k) none
        ((cast (congrArg (fun F => ∀ o, (F o).ConjugateHeatFlow) he) ν) (some k))
        ((cast (congrArg (fun F => ∀ o, (F o).ConjugateHeatFlow) he) ν) none) J =
    (C.restrictTime (inter_subset_left : A ∩ W ⊆ A)).fDistanceWithin
      (some k) none (ν (some k)) (ν none) J := by
  cases he
  rfl

/-- Construct the actual canonical source-support correspondence, with exact time sets,
compact pair convergence and point convergence through the original inclusions. -/
theorem exists_restrictSourceSupport_pairConvergence {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf)
    {D : ℕ → Set ℝ} (F : ∀ k, MetricFlow.{u} (D k))
    (μ : ∀ k, (F k).ConjugateHeatFlow) {A : Set ℝ} :
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf D
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with
      | none => Pinf
      | some k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let full : ∀ o, MetricFlow.{u} (P o).times :=
      fun o => match o with | none => Pinf.flow | some k => F k
    ∀ C : Correspondence.{u, v} full A,
    ∃ C' : Correspondence.{u, v} (fun o => (P o).flow) A,
      HEq C' (C.restrictSourceSupport μ) ∧ C'.times = C.times ∧
      (∀ J : Set ℝ,
        (∀ a b : ℝ, Icc a b ⊆ Iinf →
          volume (Icc a b \ A) = 0 ∧
          (∀ᶠ k in atTop, Icc a b ⊆ D k) ∧
          Tendsto (fun k => (C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)).fDistanceWithin
            (some k) none (μ k) Pinf.conjugate (J ∩ Icc a b)) atTop (𝓝 0)) →
        MetricFlowPair.ConvergesWithinOnCompacts P C' J) ∧
      ∀ (T : ∀ o, (P o).times) (xInf : Pinf.flow.Slice (T none))
        (x : ∀ k, (MetricFlowPair.ofConjugateHeatFlowSupport (μ k)).flow.Slice (T (some k)))
        (J : Set ℝ),
        C'.PointConvergesWithin T
          (fun o => match o with | none => xInf | some k => x k) J ↔
        C.PointConvergesWithin T
          (fun o => match o with | none => xInf | some k => (x k).val) J := by
  intro domains P full C
  let G : ∀ o, MetricFlow.{u} (P o).times := fun o => match o with
    | none => full none
    | some k => (MetricFlowPair.ofConjugateHeatFlowSupport (μ k)).flow
  have he : G = (fun o => (P o).flow) := by
    funext o
    cases o <;> rfl
  let C' : Correspondence.{u, v} (fun o => (P o).flow) A :=
    cast (congrArg (fun F => Correspondence.{u, v} F A) he) (C.restrictSourceSupport μ)
  refine ⟨C', cast_heq _ _, ?_, ?_, ?_⟩
  · exact timesTransport he (C.restrictSourceSupport μ)
  · intro J h
    apply (MetricFlowPair.convergesWithinOnCompacts_iff P C' J).mpr
    intro a b hab
    refine ⟨(h a b hab).1, (h a b hab).2.1, ?_⟩
    let ν : ∀ o, (G o).ConjugateHeatFlow := fun o => match o with
      | none => Pinf.conjugate
      | some k => (μ k).onSupport
    have hν : cast (congrArg (fun F => ∀ o, (F o).ConjugateHeatFlow) he) ν =
        (fun o => (P o).conjugate) := by
      apply eq_of_heq
      apply (cast_heq (congrArg (fun F => ∀ o, (F o).ConjugateHeatFlow) he) ν).trans
      apply Function.hfunext
      · rfl
      · intro o o' hoo
        cases hoo
        cases o <;> rfl
    have hd (k : ℕ) :
        (C'.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)).fDistanceWithin
          (some k) none (P (some k)).conjugate (P none).conjugate (J ∩ Icc a b) =
        (C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)).fDistanceWithin
          (some k) none (μ k) Pinf.conjugate (J ∩ Icc a b) := by
      have hh := windowDistanceTransport (W := Icc a b) (J := J ∩ Icc a b)
        he (C.restrictSourceSupport μ) ν k
      rw [hν] at hh
      have hcomm : (C.restrictSourceSupport μ).restrictTime
          (inter_subset_left : A ∩ Icc a b ⊆ A) =
          (C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)).restrictSourceSupport μ := by
        unfold restrictSourceSupport restrictTime
        congr 1
        funext o
        cases o <;> rfl
      have hw := congrArg (fun Q : Correspondence.{u, v} G (A ∩ Icc a b) =>
        Q.fDistanceWithin (some k) none (ν (some k)) (ν none) (J ∩ Icc a b)) hcomm
      exact hh.trans (hw.trans ((C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆
          A)).fDistanceWithin_restrictSourceSupport μ k Pinf.conjugate (J ∩ Icc a b)))
    exact ((h a b hab).2.2).congr' (Eventually.of_forall fun k => (hd k).symm)
  · intro T xInf x J
    let z : ∀ o, (G o).Slice (T o) := fun o => match o with | none => xInf | some k => x k
    let w : ∀ o, (P o).flow.Slice (T o) := fun o => match o with | none => xInf | some k => x k
    have hw : (cast (congrArg (fun F => ∀ o, (F o).Slice (T o)) he) z) = w := by
      apply eq_of_heq
      apply (cast_heq (congrArg (fun F => ∀ o, (F o).Slice (T o)) he) z).trans
      apply Function.hfunext
      · rfl
      · intro o o' hoo
        cases hoo
        cases o <;> rfl
    change C'.PointConvergesWithin T w J ↔ _
    rw [← hw]
    exact (pointTransport he (C.restrictSourceSupport μ) T z).trans
      (C.restrictSourceSupport_pointConvergesWithin_iff μ T xInf x J)
end Bamler.MetricFlow.Correspondence
