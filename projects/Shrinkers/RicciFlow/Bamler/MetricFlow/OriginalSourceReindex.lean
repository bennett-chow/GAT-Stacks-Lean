/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportDistance
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhood
import RicciFlow.Bamler.MetricFlow.PointConvergenceSubsequence

/-! # Reindexing correspondences with full original source flows

The full source slices, support pairs, original embeddings and actual admitted
time sets are retained together. The target and ambient spaces do not change.
-/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
universe u v
namespace Bamler.MetricFlow.Correspondence
/-- Reindex the full original sources while keeping the target and actual ambient spaces. -/
def reindexOriginalSources {Iinf A : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf)
    {D : ℕ → Set ℝ} (F : ∀ k, MetricFlow.{u} (D k))
    (μ : ∀ k, (F k).ConjugateHeatFlow) (κ : ℕ → ℕ) :
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf D
    let P : ∀ o, MetricFlowPair.{u} (domains o) := fun o => match o with
      | none => Pinf
      | some k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let full : ∀ o, MetricFlow.{u} (P o).times := fun o => match o with
      | none => Pinf.flow
      | some k => F k
    Correspondence.{u, v} full A →
    let domainsκ : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => D (κ k))
    let Pκ : ∀ o, MetricFlowPair.{u} (domainsκ o) := fun o => match o with
      | none => Pinf
      | some k => MetricFlowPair.ofConjugateHeatFlowSupport (μ (κ k))
    let fullκ : ∀ o, MetricFlow.{u} (Pκ o).times := fun o => match o with
      | none => Pinf.flow
      | some k => F (κ k)
    Correspondence.{u, v} fullκ A := by
  intro domains P full C domainsκ Pκ fullκ
  exact {
    Space := C.Space
    metric := C.metric
    times := fun o => C.times (o.map κ)
    subset_domain := by intro o; cases o <;> exact C.subset_domain _
    subset_ambient := fun o => C.subset_ambient (o.map κ)
    embedding := fun o => match o with
      | none => C.embedding none
      | some k => C.embedding (some (κ k))
    isometry_embedding := by intro o; cases o <;> exact C.isometry_embedding _ }

/-- Original point convergence persists on every strictly increasing subsequence. -/
theorem pointConvergesWithin_reindexOriginalSources {Iinf A J : Set ℝ} (Pinf : MetricFlowPair.{u}
  Iinf)
    {D : ℕ → Set ℝ} (F : ∀ k, MetricFlow.{u} (D k))
    (μ : ∀ k, (F k).ConjugateHeatFlow) {κ : ℕ → ℕ} (hκ : StrictMono κ) :
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf D
    let P : ∀ o, MetricFlowPair.{u} (domains o) := fun o => match o with
      | none => Pinf
      | some k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let full : ∀ o, MetricFlow.{u} (P o).times := fun o => match o with
      | none => Pinf.flow
      | some k => F k
    ∀ (C : Correspondence.{u, v} full A) (z : Pinf.flow.SpaceTime)
      (t : ∀ k, D k) (x : ∀ k, (F k).Slice (t k)),
      C.PointConvergesWithin (fun o => match o with | none => z.time | some k => t k)
        (fun o => match o with | none => z.point | some k => x k) J →
      (reindexOriginalSources Pinf F μ κ C).PointConvergesWithin
        (fun o => match o with | none => z.time | some k => t (κ k))
        (fun o => match o with | none => z.point | some k => x (κ k)) J := by
  intro domains P full C z t x hx
  have hh := hx.comp_strictMono hκ
  exact ⟨hh.1, fun a b hab => hh.2 a b hab⟩

/-- The identity reindexing preserves the entire original correspondence. -/
theorem reindexOriginalSources_id {Iinf A : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf)
    {D : ℕ → Set ℝ} (F : ∀ k, MetricFlow.{u} (D k))
    (μ : ∀ k, (F k).ConjugateHeatFlow) :
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf D
    let P : ∀ o, MetricFlowPair.{u} (domains o) := fun o => match o with
      | none => Pinf
      | some k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let full : ∀ o, MetricFlow.{u} (P o).times := fun o => match o with
      | none => Pinf.flow
      | some k => F k
    ∀ (C : Correspondence.{u, v} full A),
      reindexOriginalSources Pinf F μ id C = C := by
  intro domains P full C
  cases C
  dsimp only [reindexOriginalSources]
  congr 1
  all_goals try first | rfl | exact proof_irrel_heq _ _ | (funext o; cases o <;> rfl)
  all_goals
    apply Function.hfunext
    · rfl
    · intro o o' hoo
      cases hoo
      cases o <;> rfl

/-- Successive original-source reindexings agree with composition. -/
theorem reindexOriginalSources_comp {Iinf A : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf)
    {D : ℕ → Set ℝ} (F : ∀ k, MetricFlow.{u} (D k))
    (μ : ∀ k, (F k).ConjugateHeatFlow) :
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf D
    let P : ∀ o, MetricFlowPair.{u} (domains o) := fun o => match o with
      | none => Pinf
      | some k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let full : ∀ o, MetricFlow.{u} (P o).times := fun o => match o with
      | none => Pinf.flow
      | some k => F k
    ∀ (C : Correspondence.{u, v} full A),
      ∀ (κ σ : ℕ → ℕ),
      reindexOriginalSources Pinf (fun k => F (κ k)) (fun k => μ (κ k)) σ
        (reindexOriginalSources Pinf F μ κ C) =
        reindexOriginalSources Pinf F μ (κ ∘ σ) C := by
  intro domains P full C κ σ
  dsimp only [reindexOriginalSources, Function.comp_apply]
  congr 1
  all_goals try first | rfl | exact proof_irrel_heq _ _ | (funext o; cases o <;> rfl)
  all_goals
    apply Function.hfunext
    · rfl
    · intro o o' hoo
      cases hoo
      cases o <;> rfl

/-- Original kernel distance is unchanged by source reindexing. -/
theorem fDistanceWithin_reindexOriginalSources {Iinf A : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf)
    {D : ℕ → Set ℝ} (F : ∀ k, MetricFlow.{u} (D k))
    (μ : ∀ k, (F k).ConjugateHeatFlow) :
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf D
    let P : ∀ o, MetricFlowPair.{u} (domains o) := fun o => match o with
      | none => Pinf
      | some k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let full : ∀ o, MetricFlow.{u} (P o).times := fun o => match o with
      | none => Pinf.flow
      | some k => F k
    ∀ (C : Correspondence.{u, v} full A),
      ∀ (κ : ℕ → ℕ) (k : ℕ) (ν : (F (κ k)).ConjugateHeatFlow)
        (νInf : Pinf.flow.ConjugateHeatFlow) (J : Set ℝ),
      (reindexOriginalSources Pinf F μ κ C).fDistanceWithin (some k) none ν νInf J =
        C.fDistanceWithin (some (κ k)) none ν νInf J := by
  intro domains P full C κ k ν νInf J
  apply le_antisymm
  · apply le_fDistanceWithin
    intro r B
    exact fDistanceWithin_le_of_comparison
      ⟨B.positive, B.exceptional, B.measurable_exceptional, B.exceptional_subset,
        B.retained, B.defined, B.coupling, B.isCoupling, B.volume_le, B.kernel_cost_le⟩
  · apply le_fDistanceWithin
    intro r B
    exact fDistanceWithin_le_of_comparison
      ⟨B.positive, B.exceptional, B.measurable_exceptional, B.exceptional_subset,
        B.retained, B.defined, B.coupling, B.isCoupling, B.volume_le, B.kernel_cost_le⟩
/-- Original source reindexing also preserves distance on every restricted time window. -/
theorem fDistanceWithin_reindexOriginalSources_restrictTime {Iinf A : Set ℝ} (Pinf :
  MetricFlowPair.{u} Iinf)
    {D : ℕ → Set ℝ} (F : ∀ k, MetricFlow.{u} (D k))
    (μ : ∀ k, (F k).ConjugateHeatFlow) :
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf D
    let P : ∀ o, MetricFlowPair.{u} (domains o) := fun o => match o with
      | none => Pinf
      | some k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let full : ∀ o, MetricFlow.{u} (P o).times := fun o => match o with
      | none => Pinf.flow
      | some k => F k
    ∀ (C : Correspondence.{u, v} full A),
      ∀ (κ : ℕ → ℕ) (k : ℕ) (ν : (F (κ k)).ConjugateHeatFlow)
        (νInf : Pinf.flow.ConjugateHeatFlow) (J W : Set ℝ),
      ((reindexOriginalSources Pinf F μ κ C).restrictTime
          (inter_subset_left : A ∩ W ⊆ A)).fDistanceWithin (some k) none ν νInf J =
        (C.restrictTime (inter_subset_left : A ∩ W ⊆ A)).fDistanceWithin (some (κ k)) none ν νInf
          J := by
  intro domains P full C κ k ν νInf J W
  apply le_antisymm
  · apply le_fDistanceWithin
    intro r B
    exact fDistanceWithin_le_of_comparison
      ⟨B.positive, B.exceptional, B.measurable_exceptional, B.exceptional_subset,
        B.retained, B.defined, B.coupling, B.isCoupling, B.volume_le, B.kernel_cost_le⟩
  · apply le_fDistanceWithin
    intro r B
    exact fDistanceWithin_le_of_comparison
      ⟨B.positive, B.exceptional, B.measurable_exceptional, B.exceptional_subset,
        B.retained, B.defined, B.coupling, B.isCoupling, B.volume_le, B.kernel_cost_le⟩
end Bamler.MetricFlow.Correspondence
