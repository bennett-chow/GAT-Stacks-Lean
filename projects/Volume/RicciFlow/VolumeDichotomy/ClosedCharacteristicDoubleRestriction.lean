/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.PairConvergenceWithinWindows
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhood

/-! # Literal data under nested restrictions on an admitted finite window

These identifications retain the original points, kernels, distinguished
probabilities and comparison embeddings. Window admission remains explicit.
-/
noncomputable section
open Set Bamler Bamler.MetricFlow Bamler.MetricFlowPair
universe u v w
namespace RicciFlow.VolumeDichotomy

/-- On a window admitted in the first restriction, both actual time types
have the same real clock. -/
def closedDoubleRestrictionTimeEquiv {I J W : Set ℝ} (P : MetricFlowPair.{u} I)
    (hJ : J ⊆ I) (hW : W ⊆ J) :
    ((P.restrict hJ).restrict hW).times ≃ (P.restrict (hW.trans hJ)).times where
  toFun t := ⟨t, t.2.1, t.2.2.2⟩
  invFun t := ⟨t, t.2.1, hW t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The point identification for the same finite window changes neither
physical clock nor original spatial point. -/
def closedDoubleRestrictionPointEquiv {I J W : Set ℝ} (P : MetricFlowPair.{u} I)
    (hJ : J ⊆ I) (hW : W ⊆ J) :
    ((P.restrict hJ).restrict hW).flow.SpaceTime ≃
      (P.restrict (hW.trans hJ)).flow.SpaceTime where
  toFun z := ⟨closedDoubleRestrictionTimeEquiv P hJ hW z.time, z.point⟩
  invFun z := ⟨(closedDoubleRestrictionTimeEquiv P hJ hW).symm z.time, z.point⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The transition kernel is literally the original transition, with the
later terminal pole in the second time slot of `kernel`. -/
theorem closedDoubleRestriction_kernel {I J W : Set ℝ} (P : MetricFlowPair.{u} I)
    (hJ : J ⊆ I) (hW : W ⊆ J)
    (s t : (P.restrict (hW.trans hJ)).times) (hst : s ≤ t)
    (x : (P.restrict (hW.trans hJ)).flow.Slice t) :
    ((P.restrict hJ).restrict hW).flow.kernel
      ((closedDoubleRestrictionTimeEquiv P hJ hW).symm s)
      ((closedDoubleRestrictionTimeEquiv P hJ hW).symm t) hst x =
      (P.restrict (hW.trans hJ)).flow.kernel s t hst x := rfl

/-- Distinguished probability rows are the same actual rows under the
nested-window time identification. -/
theorem closedDoubleRestriction_probability {I J W : Set ℝ} (P : MetricFlowPair.{u} I)
    (hJ : J ⊆ I) (hW : W ⊆ J) (t : (P.restrict (hW.trans hJ)).times) :
    ((P.restrict hJ).restrict hW).conjugate.probability
      ((closedDoubleRestrictionTimeEquiv P hJ hW).symm t) =
      (P.restrict (hW.trans hJ)).conjugate.probability t := rfl

/-- With both the row truncation and ambient truncation admitted, a double
truncation retains exactly the same comparison times as the direct one. -/
theorem closedCorrespondence_double_truncate_times {ι : Type w}
    {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A B D : Set ℝ}
    (C : Correspondence.{u, v} F A) (S T : ι → Set ℝ)
    (hS : ∀ i, S i ⊆ I i) (hT : ∀ i, T i ⊆ S i)
    (hB : B ⊆ A) (hD : D ⊆ B) (i : ι) :
    ((C.truncate S hS hB).truncate T hT hD).times i =
      (C.truncate T (fun i => (hT i).trans (hS i)) (hD.trans hB)).times i := by
  ext t
  exact ⟨fun h => ⟨⟨h.1.1.1.1, h.1.2⟩, h.2⟩,
    fun h => ⟨⟨⟨⟨h.1.1, hT i h.1.2⟩, hD h.2⟩, h.1.2⟩, h.2⟩⟩

/-- The double truncation keeps the actual prescribed comparison embedding,
with no new identification of ambient spatial points. -/
theorem closedCorrespondence_double_truncate_embedding {ι : Type w}
    {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A B D : Set ℝ}
    (C : Correspondence.{u, v} F A) (S T : ι → Set ℝ)
    (hS : ∀ i, S i ⊆ I i) (hT : ∀ i, T i ⊆ S i)
    (hB : B ⊆ A) (hD : D ⊆ B) (i : ι)
    (t : ((C.truncate S hS hB).truncate T hT hD).times i) :
    ((C.truncate S hS hB).truncate T hT hD).embedding i t =
      C.embedding i ⟨t, t.2.1.1.1.1⟩ := rfl

end RicciFlow.VolumeDichotomy
