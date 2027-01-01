import Continuation.KirbySiebenmannMappingPathFiber.Paths

/-! Retain the tail of an interval path using the simplicial connection max(s,t). -/
noncomputable section
open CategoryTheory CartesianMonoidalCategory MonoidalCategory SSet Opposite
open scoped Simplicial
namespace Smoothability.SimplicialPathFiber
universe u

private def maxParameter {n : SimplexCategoryᵒᵖ} (s t : Δ[1].obj n) : Δ[1].obj n :=
  stdSimplex.objMk ((stdSimplex.asOrderHom s) ⊔ (stdSimplex.asOrderHom t))

/-- Over a parameter a the two times s,t are sent to the original interval time max(s,t). -/
def tailReindex (A : SSet.{u}) : (A ⊗ Δ[1]) ⊗ Δ[1] ⟶ A ⊗ Δ[1] where
  app n := ↾fun z => (z.1.1, maxParameter (n := n) z.1.2 z.2)
  naturality := by
    intro _ _ _
    apply ConcreteCategory.hom_ext
    intro _
    rfl

private theorem extParameter {n : SimplexCategoryᵒᵖ} {x y : Δ[1].obj n}
    (h : ∀ i, stdSimplex.asOrderHom x i = stdSimplex.asOrderHom y i) : x = y :=
  ULift.down_injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h)))

theorem start_tail (A : SSet.{u}) : ι₀ ≫ tailReindex A = 𝟙 _ := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro z
  apply Prod.ext
  · rfl
  · apply extParameter
    intro i
    exact max_eq_left (Fin.zero_le _)

theorem end_tail (A : SSet.{u}) : ι₁ ≫ tailReindex A = fst A _ ≫ ι₁ := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro z
  apply Prod.ext
  · rfl
  · apply extParameter
    intro i
    exact max_eq_right (Fin.le_last _)

theorem initial_tail (A : SSet.{u}) : (ι₀ : A ⟶ A ⊗ Δ[1]) ▷ Δ[1] ≫ tailReindex A = 𝟙 _ := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro z
  apply Prod.ext
  · rfl
  · apply extParameter
    intro i
    exact max_eq_right (Fin.zero_le _)

theorem final_tail (A : SSet.{u}) : (ι₁ : A ⟶ A ⊗ Δ[1]) ▷ Δ[1] ≫ tailReindex A = fst A _ ≫ ι₁ := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro z
  apply Prod.ext
  · rfl
  · apply extParameter
    intro i
    exact max_eq_left (Fin.le_last _)

end Smoothability.SimplicialPathFiber
