import Continuation.KirbySiebenmannMappingPathFiber.Space

/-! Lift the universal path and return its endpoint to the actual strict fiber. -/
noncomputable section
open CategoryTheory CartesianMonoidalCategory MonoidalCategory Limits SSet HomotopicalAlgebra
open SSet.modelCategoryQuillen
open scoped Simplicial
namespace Smoothability.SimplicialPathFiber
universe u
variable {E B : SSet.{u}} (p : E ⟶ B) (b : B _⦋0⦌)

/-- Include the original strict fiber using the constant path at b. -/
def strictToPath : strictFiber p b ⟶ mappingPathFiber p b :=
  liftPath p b (equalizer.ι _ _) (SSet.const b)
    ((SSet.comp_const _ _).trans
      ((equalizer.condition p (SSet.const b)).trans (SSet.comp_const _ _)).symm)
    (SSet.comp_const _ _)

theorem strictToPath_point : strictToPath p b ≫ point p b = equalizer.ι _ _ :=
  liftPath_point _ _ _ _ _ _

theorem strictToPath_track : strictToPath p b ▷ Δ[1] ≫ track p b = SSet.const b :=
  liftPath_track _ _ _ _ _ _

/-- For a Kan fibration the whole universal path lifts with the original initial point. -/
theorem exists_lifted_track (hp : Fibration p) :
    ∃ k : mappingPathFiber p b ⊗ Δ[1] ⟶ E, ι₀ ≫ k = point p b ∧ k ≫ p = track p b := by
  have sq : CommSq (point p b) ι₀ p (track p b) := ⟨(start_track p b).symm⟩
  have : sq.HasLift := (HornTransport.cylinder_endpoint_lifting p hp _).1.sq_hasLift sq
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- Take the genuine final endpoint of the lifted path in the equalizer strict fiber. -/
def liftedEndpoint (k : mappingPathFiber p b ⊗ Δ[1] ⟶ E) (hk : k ≫ p = track p b) :
    mappingPathFiber p b ⟶ strictFiber p b :=
  equalizer.lift (ι₁ ≫ k) (by
    rw [Category.assoc, hk, end_track, SSet.comp_const])

theorem liftedEndpoint_ι (k : mappingPathFiber p b ⊗ Δ[1] ⟶ E) (hk : k ≫ p = track p b) :
    liftedEndpoint p b k hk ≫ equalizer.ι _ _ = ι₁ ≫ k := equalizer.lift_ι _ _

/-- A cylinder with the prescribed endpoints gives an ordinary simplicial homotopy. -/
def ofCylinder {A D : SSet.{u}} {f g : A ⟶ D} (w : A ⊗ Δ[1] ⟶ D)
    (h₀ : ι₀ ≫ w = f) (h₁ : ι₁ ≫ w = g) : SSet.Homotopy f g where
  h := w
  h₀ := h₀
  h₁ := h₁
  rel := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro z
    exact False.elim z.1.2

end Smoothability.SimplicialPathFiber
