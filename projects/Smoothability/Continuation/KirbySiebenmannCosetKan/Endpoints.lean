import Continuation.KirbySiebenmannCosetKan.Horn
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-! Relative endpoint lifting in the actual simplicial interval over an arbitrary parameter. -/
noncomputable section
open CategoryTheory CartesianMonoidalCategory MonoidalCategory SSet Opposite HomotopicalAlgebra
open scoped Simplicial
open SSet.modelCategoryQuillen
namespace Smoothability.HornTransport
universe u

private theorem one_horn_value (k : Fin 2) {n : SimplexCategoryᵒᵖ}
    (x : (horn.{u} 1 k).obj n) (j : Fin (n.unop.len + 1)) : stdSimplex.asOrderHom x.val j = k := by
  obtain ⟨r, hrk, hr⟩ := (mem_horn_iff_notMem_range x.val k).mp x.property
  have two : ∀ (r k a : Fin 2), r ≠ k → a ≠ k → a = r := by decide
  by_contra h
  exact hr ⟨j, two r k _ hrk h⟩

/-- The inclusion of the zero one-horn acts as the genuine initial endpoint on
the interval coordinate, over every simplicial parameter. -/
theorem whisker_zero_horn_endpoint (A : SSet.{u}) :
    A ◁ (horn 1 (0 : Fin 2)).ι = fst A _ ≫ (ι₀ : A ⟶ A ⊗ Δ[1]) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨x, y⟩
  apply Prod.ext
  · rfl
  · apply ULift.down_injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext j
    exact one_horn_value 0 y j

private def oneHornPoint (k : Fin 2) : (horn.{u} 1 k : SSet) _⦋0⦌ := by
  refine ⟨stdSimplex.const 1 k (op ⦋0⦌), (mem_horn_iff_notMem_range _ _).mpr ?_⟩
  obtain ⟨j, hj⟩ := exists_ne k
  exact ⟨j, hj, fun ⟨_, h⟩ => hj h.symm⟩

private def productOneHornIso (A : SSet.{u}) (k : Fin 2) :
    A ≅ A ⊗ (horn 1 k : SSet) where
  hom := lift (𝟙 A) (SSet.const (oneHornPoint k))
  inv := fst _ _
  hom_inv_id := by simp
  inv_hom_id := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨x, y⟩
    change (x, (SSet.const (oneHornPoint k) : A ⟶ (horn 1 k : SSet)).app n x) = (x, y)
    apply Prod.ext
    · rfl
    apply Subtype.ext
    apply ULift.down_injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext j
    exact (one_horn_value k y j).symm

private theorem endpoint_anodyne (A : SSet.{u}) (k : Fin 2) :
    anodyneExtensions (lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm k))) := by
  let e := productOneHornIso A k
  have ha := (anodyneExtensions.horn_ι (n := 1) k).whiskerLeft A
  have he : e.hom ≫ (A ◁ (horn 1 k).ι) =
      lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm k)) := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  rw [← he]
  exact anodyneExtensions.comp_mem _ _ (anodyneExtensions.of_isIso _) ha

/-- A genuine Kan fibration lifts an entire parameterized simplicial interval from
a specified lift at either endpoint. -/
theorem cylinder_endpoint_lifting {E B : SSet.{u}} (p : E ⟶ B) (hp : Fibration p)
    (A : SSet.{u}) :
    HasLiftingProperty (ι₀ : A ⟶ A ⊗ Δ[1]) p ∧ HasLiftingProperty (ι₁ : A ⟶ A ⊗ Δ[1]) p :=
  ⟨endpoint_anodyne A 0 _ ((SSet.modelCategoryQuillen.fibration_iff _).mp hp),
    endpoint_anodyne A 1 _ ((SSet.modelCategoryQuillen.fibration_iff _).mp hp)⟩

end Smoothability.HornTransport
