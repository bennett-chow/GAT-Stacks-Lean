import Continuation.KirbySiebenmannBarFiberFibration.Frame
import Continuation.KirbySiebenmannCosetKan.Cosets

/-! Kan lifting of the forgetful projection of the original coset action bar. -/
noncomputable section
open CategoryTheory SSet HomotopicalAlgebra Opposite
open scoped Simplicial
open SSet.modelCategoryQuillen
namespace Smoothability.TopologicalHomeomorphismFamily
universe u

/-- Every simplex in the actual classifying bar has a homogeneous frame. -/
theorem exists_homogeneousFrame (G : SimplicialObject GrpCat.{u}) (n : SimplexCategory)
    (b : stdSimplex.obj n ⟶ diagonalBar.obj G) :
    ∃ a : stdSimplex.obj n ⟶ homogeneousEG G, a ≫ homogeneousBarMap G = b := by
  let e := homogeneousOrbitIsoBar G
  let z := (e.inv.app (op n)) (SSet.yonedaEquiv b)
  obtain ⟨k, hk⟩ := QuotientGroup.mk_surjective
    (s := homogeneousRightSubgroup n.len (⊤ : Subgroup (G.obj (op n)))) z
  have h := congrArg (fun x => e.hom.app (op n) x) hk
  have he : (homogeneousBarMap G).app (op n) k = SSet.yonedaEquiv b := by
    calc
      _ = e.hom.app (op n) z := h
      _ = _ := ConcreteCategory.congr_hom (e.inv_hom_id_app (op n)) (SSet.yonedaEquiv b)
  let a : (homogeneousEG G).obj (op n) := k
  have h₁ := SSet.yonedaEquiv_symm_comp (n := n) a (homogeneousBarMap G)
  have h₂ := congrArg (SSet.yonedaEquiv (X := diagonalBar.obj G) (n := n)).symm he
  exact ⟨SSet.yonedaEquiv.symm a, h₁.trans (h₂.trans (Equiv.symm_apply_apply _ _))⟩

/-- The genuine action projection onto the original TOP bar is a Kan fibration.
Over a chosen homogeneous frame the fiber coordinate is the original simplicial
coset. The filler extends that coordinate for the entire given horn. -/
theorem actionBarProjection_fibration (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Fibration (actionBarProjection F) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ h
  simp only [J, MorphismProperty.iSup_iff] at h
  obtain ⟨n, ⟨i⟩⟩ := h
  have : KanComplex (topPLCosetSSet F) := topPLCosetSSet_kanComplex F
  exact lifting_of_framed_fibers (K := topPLCosetSSet F) (horn (n + 1) i).ι
    (homogeneousBarMap (simplicial F))
    (actionBarProjection F) (fun k => actionRowInFrame F k.unop)
    (actionRowInFrame_map F) (fun k => actionRowInFrame_projection F k.unop)
    (fun k => actionRowInFrame_unique F k.unop) (exists_homogeneousFrame _ _)
    (fun f => KanComplex.hornFilling f)

end Smoothability.TopologicalHomeomorphismFamily
