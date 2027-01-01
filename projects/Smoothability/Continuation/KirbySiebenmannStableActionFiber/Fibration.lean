import Continuation.KirbySiebenmannStableActionFiber.Tower
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable

/-! Relative Kan lifting in the genuine stable action projection. -/
noncomputable section
open CategoryTheory Limits SSet HomotopicalAlgebra
open scoped Simplicial
open SSet.modelCategoryQuillen
namespace Smoothability.TopologicalHomeomorphismFamily

/-- Relative lifting descends to a sequential colimit for every fixed simplicial
map between finitely presentable objects. -/
theorem lifting_colimMap_of_sequence {S D : SSet.{0}} [IsFinitelyPresentable.{0} S]
    [IsFinitelyPresentable.{0} D] (j : S ⟶ D) {T Q : ℕ ⥤ SSet.{0}} (p : T ⟶ Q)
    (hf : ∀ k, HasLiftingProperty j (p.app k)) : HasLiftingProperty j (colimMap p) := by
  refine ⟨fun {a b} sq => ?_⟩
  let P := colimMap p
  obtain ⟨k, a', ha⟩ := IsFinitelyPresentable.exists_hom_of_isColimit (colimit.isColimit T) a
  obtain ⟨m, b', hb⟩ := IsFinitelyPresentable.exists_hom_of_isColimit (colimit.isColimit Q) b
  have he : (a' ≫ p.app k) ≫ colimit.ι Q k = (j ≫ b') ≫ colimit.ι Q m := by
    calc
      _ = a' ≫ p.app k ≫ colimit.ι Q k := Category.assoc _ _ _
      _ = a' ≫ colimit.ι T k ≫ P := congrArg (a' ≫ ·) (ι_colimMap p k).symm
      _ = a ≫ P :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ P) ha)
      _ = j ≫ b := sq.w
      _ = _ := (congrArg (j ≫ ·) hb.symm).trans (Category.assoc _ _ _).symm
  obtain ⟨l, u, v, hl⟩ := IsFinitelyPresentable.exists_eq_of_isColimit (colimit.isColimit Q)
    (a' ≫ p.app k) (j ≫ b') he
  let A := a' ≫ T.map u
  let B := b' ≫ Q.map v
  have hs : CommSq A j (p.app l) B := ⟨by
    change (a' ≫ T.map u) ≫ p.app l = j ≫ b' ≫ Q.map v
    rw [Category.assoc, p.naturality u, ← Category.assoc, hl, Category.assoc]⟩
  have : hs.HasLift := (hf l).sq_hasLift hs
  refine ⟨⟨{ l := hs.lift ≫ colimit.ι T l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [← Category.assoc, hs.fac_left]
    change (a' ≫ T.map u) ≫ colimit.ι T l = a
    exact (Category.assoc _ _ _).trans ((congrArg (a' ≫ ·) (colimit.w T u)).trans ha)
  · calc
      _ = hs.lift ≫ colimit.ι T l ≫ P := Category.assoc _ _ _
      _ = hs.lift ≫ p.app l ≫ colimit.ι Q l := congrArg (hs.lift ≫ ·) (ι_colimMap p l)
      _ = B ≫ colimit.ι Q l := (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ colimit.ι Q l) hs.fac_right)
      _ = b' ≫ Q.map v ≫ colimit.ι Q l := Category.assoc _ _ _
      _ = b := (congrArg (b' ≫ ·) (colimit.w Q v)).trans hb

/-- The sequential colimit of actual Kan fibrations is a Kan fibration. A finite
horn, its prescribed simplex, and the equality over the base reach a common stage. -/
theorem fibration_colimMap_of_sequence {T Q : ℕ ⥤ SSet.{0}} (p : T ⟶ Q)
    (hf : ∀ k, Fibration (p.app k)) : Fibration (colimMap p) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ h
  simp only [J, MorphismProperty.iSup_iff] at h
  obtain ⟨n, ⟨i⟩⟩ := h
  exact lifting_colimMap_of_sequence (horn (n + 1) i).ι p fun k =>
    (SSet.modelCategoryQuillen.fibration_iff _).mp (hf k) _ (horn_ι_mem_J _ i)

/-- The original stabilized action-bar projection is a Kan fibration. -/
theorem stableActionBarProjection_fibration (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Fibration (stableActionBarProjection F) :=
  fibration_colimMap_of_sequence (actionBarTowerProjection F)
    (fun k => actionBarProjection_fibration (realAxisModel F k))

end Smoothability.TopologicalHomeomorphismFamily
