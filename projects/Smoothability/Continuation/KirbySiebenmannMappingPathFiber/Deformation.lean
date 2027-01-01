import Continuation.KirbySiebenmannMappingPathFiber.Interval
import Continuation.KirbySiebenmannMappingPathFiber.Lift

/-! The actual strict fiber of a Kan fibration is equivalent to its native mapping-path fiber. -/
noncomputable section
open CategoryTheory CartesianMonoidalCategory MonoidalCategory Limits SSet HomotopicalAlgebra
open SSet.modelCategoryQuillen
open scoped Simplicial
namespace Smoothability.SimplicialPathFiber
universe u
variable {E B : SSet.{u}} (p : E ⟶ B) (b : B _⦋0⦌)

private def strictDeformation (k : mappingPathFiber p b ⊗ Δ[1] ⟶ E)
    (h₀ : ι₀ ≫ k = point p b) (hp : k ≫ p = track p b) :
    SSet.Homotopy (𝟙 _) (strictToPath p b ≫ liftedEndpoint p b k hp) := by
  let w := (strictToPath p b ▷ Δ[1]) ≫ k
  have hw : w ≫ p = w ≫ SSet.const b := by
    rw [show w = strictToPath p b ▷ Δ[1] ≫ k from rfl, Category.assoc, hp,
      strictToPath_track, SSet.comp_const]
  apply ofCylinder (equalizer.lift w hw)
  · apply (cancel_mono (equalizer.ι p (SSet.const b))).mp
    rw [Category.assoc, equalizer.lift_ι, Category.id_comp]
    change ι₀ ≫ (strictToPath p b ▷ Δ[1]) ≫ k = _
    rw [← Category.assoc, ι₀_comp, Category.assoc, h₀, strictToPath_point]
  · apply (cancel_mono (equalizer.ι p (SSet.const b))).mp
    rw [Category.assoc, equalizer.lift_ι, Category.assoc, liftedEndpoint_ι]
    change ι₁ ≫ (strictToPath p b ▷ Δ[1]) ≫ k = _
    rw [← Category.assoc, ι₁_comp, Category.assoc]

private def pathDeformation (k : mappingPathFiber p b ⊗ Δ[1] ⟶ E)
    (h₀ : ι₀ ≫ k = point p b) (hp : k ≫ p = track p b) :
    SSet.Homotopy (𝟙 _) (liftedEndpoint p b k hp ≫ strictToPath p b) := by
  let P := mappingPathFiber p b
  let w := tailReindex P ≫ track p b
  have wz : ι₀ ≫ w = k ≫ p := by
    rw [show w = tailReindex P ≫ track p b from rfl, ← Category.assoc, start_tail,
      Category.id_comp, hp]
  have wo : ι₁ ≫ w = SSet.const b := by
    rw [show w = tailReindex P ≫ track p b from rfl, ← Category.assoc, end_tail, Category.assoc,
      end_track, SSet.comp_const]
  let H := liftPath p b k w wz wo
  have hH : H ≫ point p b = k := liftPath_point _ _ _ _ _ _
  have hT : H ▷ Δ[1] ≫ track p b = w := liftPath_track _ _ _ _ _ _
  apply ofCylinder H
  · apply hom_ext p b
    · rw [Category.assoc, hH, h₀, Category.id_comp]
    · rw [comp_whiskerRight_assoc, hT, id_whiskerRight, Category.id_comp]
      change (ι₀ : P ⟶ _) ▷ Δ[1] ≫ tailReindex P ≫ track p b = _
      rw [← Category.assoc, initial_tail, Category.id_comp]
  · apply hom_ext p b
    · rw [Category.assoc, hH, Category.assoc, strictToPath_point, liftedEndpoint_ι]
    · rw [comp_whiskerRight_assoc, hT, comp_whiskerRight_assoc, strictToPath_track, SSet.comp_const]
      change (ι₁ : P ⟶ _) ▷ Δ[1] ≫ tailReindex P ≫ track p b = _
      rw [← Category.assoc, final_tail, Category.assoc, end_track, SSet.comp_const]

/-- The constant-path inclusion of the strict fiber of a genuine Kan fibration
has an inverse up to simplicial homotopy on both sides. -/
theorem strictToPath_homotopyEquivalence (hp : Fibration p) :
    ∃ r : mappingPathFiber p b ⟶ strictFiber p b,
      Nonempty (SSet.Homotopy (𝟙 _) (strictToPath p b ≫ r)) ∧
      Nonempty (SSet.Homotopy (𝟙 _) (r ≫ strictToPath p b)) := by
  obtain ⟨k, h₀, hk⟩ := exists_lifted_track p b hp
  exact ⟨liftedEndpoint p b k hk, ⟨strictDeformation p b k h₀ hk⟩, ⟨pathDeformation p b k h₀ hk⟩⟩

end Smoothability.SimplicialPathFiber
