/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalPointSubsequence
import RicciFlow.Bamler.MetricFlow.PointConvergenceSubsequence

/-! # Point convergence in the actual varying-row subsequence

The proof works interval by interval, without converting a generic
Option.map correspondence into a varying-family correspondence.
-/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology
universe u v
namespace RicciFlow.VolumeDichotomy

/-- A single selected representative on the native reindexed family, with
both endpoint and stage equalities stated in their common physical spaces. -/
theorem original_selected_representative_on_varying_rows
    {I : ℕ → Set ℝ} {L A J : Set ℝ} (P : ∀ k, MetricFlowPair.{u} (I k))
    (Q : MetricFlowPair.{u} L) (C : Correspondence.{u, v} (fun o => (varyingFamily P Q o).flow) A)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (X : ∀ o, (varyingFamily P Q o).flow.SpaceTime)
    (hX : C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) J) :
    let T := varyingFamily (I := I ∘ σ) (fun k => P (σ k)) Q
    ∃ Y : ∀ o, (T o).flow.SpaceTime, @Eq Q.flow.SpaceTime (Y none) (X none) ∧
      (varyingReindex C σ).PointConvergesWithin (fun o => (Y o).time) (fun o => (Y o).point) J ∧
      ∀ k, @Eq (P (σ k)).flow.SpaceTime (Y (some k)) (X (some (σ k))) := by
  let Y : ∀ o, (varyingFamily (I := I ∘ σ) (fun k => P (σ k)) Q o).flow.SpaceTime :=
    fun o => match o with
    | none => X none
    | some k => X (some (σ k))
  exact ⟨Y,rfl,original_varying_points_subsequence_converge C σ hσ X hX,fun _ => rfl⟩

/-- A point already supplied on the prescribed reindexed comparison is also
a representative on the native varying family. All times and kernels agree. -/
theorem original_reindexed_point_on_varying_rows
    {I : ℕ → Set ℝ} {L A J : Set ℝ} (P : ∀ k, MetricFlowPair.{u} (I k))
    (Q : MetricFlowPair.{u} L) (C : Correspondence.{u, v} (fun o => (varyingFamily P Q o).flow) A)
    (σ : ℕ → ℕ) (X : ∀ o : Option ℕ, (varyingFamily P Q (o.map σ)).flow.SpaceTime)
    (hX : (C.reindex (Option.map σ)).PointConvergesWithin (fun o => (X o).time)
      (fun o => (X o).point) J) :
    let T := varyingFamily (I := I ∘ σ) (fun k => P (σ k)) Q
    ∃ Y : ∀ o, (T o).flow.SpaceTime, @Eq Q.flow.SpaceTime (Y none) (X none) ∧
      (varyingReindex C σ).PointConvergesWithin (fun o => (Y o).time) (fun o => (Y o).point) J ∧
      ∀ k, @Eq (P (σ k)).flow.SpaceTime (Y (some k)) (X (some k)) := by
  let Y : ∀ o, (varyingFamily (I := I ∘ σ) (fun k => P (σ k)) Q o).flow.SpaceTime :=
    fun o => match o with
    | none => X none
    | some k => X (some k)
  exact ⟨Y,rfl,⟨hX.1,fun a b hab => hX.2 a b hab⟩,fun _ => rfl⟩

end RicciFlow.VolumeDichotomy
