import Continuation.KirbySiebenmannHomogeneousBar.Torsor
import Continuation.KirbySiebenmannHomogeneousBar.Quotient

/-! Relative Kan lifting for the actual homogeneous EG-to-orbit projections. -/
noncomputable section
open CategoryTheory Opposite HomotopicalAlgebra
open SSet.modelCategoryQuillen
namespace Smoothability.TopologicalHomeomorphismFamily
universe u
variable (G : SimplicialObject GrpCat.{u}) (H : ∀ n, Subgroup (G.obj n))
  (hH : ∀ {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (g : G.obj n), g ∈ H n → G.map f g ∈ H m)

private def homogeneousSubgroupDiagram : SimplicialObject GrpCat.{u} where
  obj n := GrpCat.of (H n)
  map f := GrpCat.ofHom {
    toFun := fun g => ⟨G.map f g.val, hH f g.val g.property⟩
    map_one' := Subtype.ext (G.map f).hom.map_one
    map_mul' a b := Subtype.ext ((G.map f).hom.map_mul a.val b.val) }
  map_id n := by
    apply GrpCat.ext
    intro a
    exact Subtype.ext (congrArg (fun h : G.obj n ⟶ G.obj n => h a.val) (G.map_id n))
  map_comp f g := by
    apply GrpCat.ext
    intro a
    exact Subtype.ext (congrArg (fun h : G.obj _ ⟶ G.obj _ => h a.val) (G.map_comp f g))

/-- The canonical projection of the actual homogeneous tuple simplicial set onto any
preserved subgroup's right orbits is a Kan fibration. The transporter in a strict
fiber is the same subgroup element at all vertices, uniquely determined by freeness. -/
theorem homogeneousOrbitProjection_fibration : Fibration (homogeneousOrbitProjection G H hH) := by
  let K := homogeneousSubgroupDiagram G H hH
  let act (n : SimplexCategoryᵒᵖ) (x : (homogeneousEG G).obj n) (k : K.obj n) :
      (homogeneousEG G).obj n := fun i => x i * (k : H n).val
  apply fibration_of_unique_simplicial_transport (homogeneousOrbitProjection G H hH) K act
  · intro n m f x k
    funext i
    exact (G.map f).hom.map_mul _ _
  · intro n x k
    apply Eq.symm
    exact (homogeneous_orbit_eq_iff n.unop.len (H n) _ _).mpr
      ⟨(k : H n).val, (k : H n).property, fun _ => rfl⟩
  · intro n x y he
    obtain ⟨k, hk, hxy⟩ := (homogeneous_orbit_eq_iff n.unop.len (H n) x y).mp he
    have h : (fun i => x i * k) = y := funext fun i => (hxy i).symm
    refine ⟨(⟨k, hk⟩ : H n), h, fun l hl => ?_⟩
    apply Subtype.ext
    exact homogeneous_right_free G n x (hl.trans h.symm)
  · intro n
    exact QuotientGroup.mk_surjective (s := homogeneousRightSubgroup n.unop.len (H n))

end Smoothability.TopologicalHomeomorphismFamily
