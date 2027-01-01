import Continuation.KirbySiebenmannSimplicialPL.Stabilization
import Mathlib.GroupTheory.Coset.Defs

/-! The actual simplicial set of left cosets of the joint-PL subgroup in each model dimension. -/
noncomputable section
open CategoryTheory
open scoped Simplicial
namespace Smoothability.TopologicalHomeomorphismFamily

universe u
variable (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In each simplicial degree the carrier consists of left cosets of the genuine PL
homeomorphism families inside the original whole-fiber topological families. -/
abbrev topPLCosets (n : SimplexCategory) :=
  TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj n) F ⧸ simplexPLSubgroup F n

private def cosetMap {G H : Type*} [Group G] [Group H]
    {S : Subgroup G} {T : Subgroup H} (f : G →* H) (hf : ∀ x ∈ S, f x ∈ T) :
    G ⧸ S → H ⧸ T :=
  Quotient.map' f fun a b h => by
    apply QuotientGroup.leftRel_apply.mpr
    have ht := hf (a⁻¹ * b) (QuotientGroup.leftRel_apply.mp h)
    rwa [map_mul, map_inv] at ht

private def topPLCosetsPullback {m n : SimplexCategory} (f : m ⟶ n) :
    topPLCosets F n → topPLCosets F m :=
  cosetMap (pullback (SimplexCategory.toTop₀.map f).hom)
    (fun _ h => simplexPullback_mem_plSubgroup F f h)

/-- The original face and degeneracy maps descend to the left cosets. -/
def topPLCosetSSet : SSet.{u} where
  obj n := topPLCosets F n.unop
  map f := ↾(topPLCosetsPullback F f.unop)
  map_id n := by
    ext q
    refine QuotientGroup.induction_on q fun e => ?_
    exact congrArg QuotientGroup.mk
      (congrArg (fun h : (simplicial F).obj n ⟶ (simplicial F).obj n => h e)
        ((simplicial F).map_id n))
  map_comp f g := by
    ext q
    refine QuotientGroup.induction_on q fun e => ?_
    exact congrArg QuotientGroup.mk
      (congrArg (fun h : (simplicial F).obj _ ⟶ (simplicial F).obj _ => h e)
        ((simplicial F).map_comp f g))

/-- The projection sends each original topological simplex to its own coset. -/
def topPLProjection : simplicialSet F ⟶ topPLCosetSSet F where
  app n := ↾(QuotientGroup.mk (s := simplexPLSubgroup F n.unop))
  naturality _ _ _ := by ext; rfl

/-- Every simplex of the actual coset model has an original representative. -/
theorem topPLProjection_surjective (n : SimplexCategory) :
    Function.Surjective ((topPLProjection F).app (.op n)) :=
  QuotientGroup.mk_surjective (s := simplexPLSubgroup F n)

/-- Equality of projected representatives uses precisely the membership of their
pointwise group difference in the original jointly PL subgroup. -/
theorem topPLProjection_eq_iff (n : SimplexCategory)
    (e d : TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj n) F) :
    (topPLProjection F).app (.op n) e = (topPLProjection F).app (.op n) d ↔
      e⁻¹ * d ∈ simplexPLSubgroup F n := QuotientGroup.eq

/-- Stabilization descends to the left-coset simplicial set using the original
stabilization that fixes each vector in the new factor. -/
def topPLCosetStabilization (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    topPLCosetSSet F ⟶ topPLCosetSSet (F × V) where
  app _ := ↾(cosetMap (stabilize V) (fun _ h => stabilize_mem_plSubgroup V h))
  naturality := by
    intro _ _ f
    ext q
    refine QuotientGroup.induction_on q fun e => ?_
    exact congrArg QuotientGroup.mk (stabilize_pullback V (SimplexCategory.toTop₀.map f.unop).hom e)

/-- Projecting an original stabilized family agrees exactly with stabilizing its coset. -/
theorem topPLCosetStabilization_projection (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    topPLProjection F ≫ topPLCosetStabilization F V =
      Functor.whiskerRight (simplicialStabilization F V) (forget GrpCat) ≫
        topPLProjection (F × V) := by
  apply SSet.hom_ext
  intro n
  ext e
  rfl

end Smoothability.TopologicalHomeomorphismFamily
