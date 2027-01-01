import Continuation.KirbySiebenmannCosets.Quotient
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.Equivalence

/-! Exact isotropy of the identity coset and its original inclusion into the action groupoid. -/
noncomputable section
open CategoryTheory
namespace Smoothability.TopologicalHomeomorphismFamily

universe u
variable {G : Type u} [Group G] (H : Subgroup G)

private theorem fixes_base_iff (a : G) :
    a • (QuotientGroup.mk (s := H) 1) = QuotientGroup.mk 1 ↔ a ∈ H := by
  change a ∈ MulAction.stabilizer G (QuotientGroup.mk (s := H) 1) ↔ a ∈ H
  rw [MulAction.stabilizer_quotient]

/-- A subgroup acts by its actual elements as arrows at its own identity coset. -/
def cosetStabilizerFunctor : SingleObj H ⥤ ActionCategory G (G ⧸ H) where
  obj _ := ActionCategory.objEquiv G (G ⧸ H) (QuotientGroup.mk 1)
  map a := by
    let b : H := a
    exact Functor.Elements.homMk b.val ((fixes_base_iff H b.val).mpr b.property)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- This exact functor is an equivalence. Fullness is the stabilizer equality,
faithfulness compares the original labels, and every coset is reached by left translation. -/
instance cosetStabilizerFunctor_isEquivalence : (cosetStabilizerFunctor H).IsEquivalence where
  faithful := ⟨fun h => Subtype.ext (congrArg Functor.Elements.Hom.hom h)⟩
  full := ⟨fun {x y} f => by
    have hf : f.hom ∈ H := (fixes_base_iff H _).mp f.map_val
    exact ⟨(⟨f.hom, hf⟩ : H), Functor.Elements.hom_ext rfl⟩⟩
  essSurj := ⟨fun x => by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (QuotientGroup.mk (s := H) 1) x.back
    let f : (cosetStabilizerFunctor H).obj (SingleObj.star H) ⟶ x := Functor.Elements.homMk g hg
    exact ⟨SingleObj.star H, ⟨asIso f⟩⟩⟩

/-- Forgetting the coset takes the stabilizer arrow to its original element of the group. -/
theorem cosetStabilizerFunctor_comp_projection :
    cosetStabilizerFunctor H ⋙ ActionCategory.π G (G ⧸ H) = H.subtype.toFunctor := by
  exact CategoryTheory.Functor.ext (fun _ => rfl)

/-- For the original simplex-indexed family groups, the identity-coset stabilizer is
exactly the original jointly PL subgroup, with its original group multiplication. -/
theorem topPLCoset_stabilizer (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : SimplexCategory) :
    MulAction.stabilizer (TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj n) F)
      (QuotientGroup.mk (s := simplexPLSubgroup F n) 1) = simplexPLSubgroup F n :=
  MulAction.stabilizer_quotient _

end Smoothability.TopologicalHomeomorphismFamily
