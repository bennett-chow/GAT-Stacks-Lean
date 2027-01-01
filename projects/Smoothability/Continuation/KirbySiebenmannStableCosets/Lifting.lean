import Continuation.KirbySiebenmannStableCosets.Representatives
import Continuation.KirbySiebenmannCosets.Lifting
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable

/-! Kan lifting for the stable projection on its actual sequential simplicial colimit. -/
noncomputable section
open CategoryTheory Limits SSet HomotopicalAlgebra
open scoped Simplicial
open SSet.modelCategoryQuillen
namespace Smoothability.TopologicalHomeomorphismFamily

/-- Every original horn over a simplex of the stabilized coset model lifts through the
stable projection. Both prescribed maps and their commutativity descend to a common
finite stage, where the actual finite-stage TOP-to-coset projection supplies the filler. -/
theorem stableTopPLProjection_fibration (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Fibration (stableTopPLProjection F) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ h
  simp only [J, MorphismProperty.iSup_iff] at h
  obtain ⟨n, ⟨i⟩⟩ := h
  refine ⟨fun {a b} sq => ?_⟩
  let j := (horn.{0} (n + 1) i).ι
  let T := topFamilyTower F
  let Q := topPLCosetTower F
  let P : colimit T ⟶ colimit Q := stableTopPLProjection F
  change (horn (n + 1) i : SSet) ⟶ colimit T at a
  change Δ[n + 1] ⟶ colimit Q at b
  obtain ⟨k, a', ha⟩ := IsFinitelyPresentable.exists_hom_of_isColimit (colimit.isColimit T) a
  obtain ⟨m, b', hb⟩ := IsFinitelyPresentable.exists_hom_of_isColimit (colimit.isColimit Q) b
  let p : T ⟶ Q := topPLTowerProjection F
  have hstage (r : ℕ) : colimit.ι T r ≫ P = p.app r ≫ colimit.ι Q r :=
    stableTopPLProjection_stage F r
  have he : (a' ≫ p.app k) ≫ colimit.ι Q k = (j ≫ b') ≫ colimit.ι Q m := by
    calc
      _ = a' ≫ p.app k ≫ colimit.ι Q k := Category.assoc _ _ _
      _ = a' ≫ colimit.ι T k ≫ P := congrArg (a' ≫ ·) (hstage k).symm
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
  have hf : Fibration (p.app l) := topPLProjection_fibration (realAxisModel F l)
  have hrlp : HasLiftingProperty j (p.app l) :=
    (SSet.modelCategoryQuillen.fibration_iff _).mp hf _ (horn_ι_mem_J _ i)
  have : hs.HasLift := hrlp.sq_hasLift hs
  refine ⟨⟨{ l := hs.lift ≫ colimit.ι T l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · change j ≫ hs.lift ≫ colimit.ι T l = a
    rw [← Category.assoc, hs.fac_left]
    change (a' ≫ T.map u) ≫ colimit.ι T l = a
    exact (Category.assoc _ _ _).trans ((congrArg (a' ≫ ·) (colimit.w T u)).trans ha)
  · calc
      _ = hs.lift ≫ colimit.ι T l ≫ P := Category.assoc _ _ _
      _ = hs.lift ≫ p.app l ≫ colimit.ι Q l := congrArg (hs.lift ≫ ·) (hstage l)
      _ = B ≫ colimit.ι Q l := (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ colimit.ι Q l) hs.fac_right)
      _ = b' ≫ Q.map v ≫ colimit.ι Q l := Category.assoc _ _ _
      _ = b := (congrArg (b' ≫ ·) (colimit.w Q v)).trans hb

end Smoothability.TopologicalHomeomorphismFamily
