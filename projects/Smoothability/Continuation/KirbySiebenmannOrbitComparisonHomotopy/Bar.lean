import Continuation.KirbySiebenmannOrbitComparisonHomotopy.Retraction

/-! The actual PL-to-action map is a homotopy equivalence in the original diagonal bars. -/
noncomputable section
open CategoryTheory MonoidalCategory SSet
open scoped Simplicial
namespace Smoothability.TopologicalHomeomorphismFamily
universe u

private theorem transport_retraction {A A' B B' : SSet.{u}} (s : A ≅ A') (t : B ≅ B')
    (i : A ⟶ B) (f : A' ⟶ B') (hf : i ≫ t.hom = s.hom ≫ f) (r : B ⟶ A)
    (hi : i ≫ r = 𝟙 A) (H : SSet.Homotopy (r ≫ i) (𝟙 B)) :
    ∃ q : B' ⟶ A', f ≫ q = 𝟙 _ ∧ Nonempty (SSet.Homotopy (q ≫ f) (𝟙 B')) := by
  let q := t.inv ≫ r ≫ s.hom
  have hi' : f ≫ t.inv = s.inv ≫ i := by
    apply (cancel_mono t.hom).mp
    rw [Category.assoc, t.inv_hom_id, Category.comp_id, Category.assoc, hf, s.inv_hom_id_assoc]
  refine ⟨q, ?_, ⟨?_⟩⟩
  · change f ≫ t.inv ≫ r ≫ s.hom = _
    rw [← Category.assoc, hi', Category.assoc, ← Category.assoc i, hi,
      Category.id_comp, s.inv_hom_id]
  · refine {
      h := t.inv ▷ Δ[1] ≫ H.h ≫ t.hom
      h₀ := ?_
      h₁ := ?_
      rel := ?_ }
    · change ι₀ ≫ t.inv ▷ Δ[1] ≫ H.h ≫ t.hom = (t.inv ≫ r ≫ s.hom) ≫ f
      rw [← Category.assoc, ι₀_comp, Category.assoc, ← Category.assoc (ι₀ : B ⟶ _) _ _, H.h₀,
        Category.assoc r, hf, Category.assoc, Category.assoc]
    · change ι₁ ≫ t.inv ▷ Δ[1] ≫ H.h ≫ t.hom = 𝟙 B'
      rw [← Category.assoc, ι₁_comp, Category.assoc, ← Category.assoc (ι₁ : B ⟶ _) _ _, H.h₁,
        Category.id_comp, t.inv_hom_id]
    · apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro z
      exact False.elim z.1.2

/-- For the literal original PL-to-action bar map there is a strict retraction
and an ordinary simplicial homotopy of the other composite to the identity. -/
theorem plBarToActionBar_homotopyEquivalence (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∃ r : topPLActionBar F ⟶ plBar F, plBarToActionBar F ≫ r = 𝟙 _ ∧
      Nonempty (SSet.Homotopy (r ≫ plBarToActionBar F) (𝟙 _)) := by
  obtain ⟨r, hi, ⟨H⟩⟩ := homogeneousPLFamilyOrbitInclusion_homotopyEquivalence F
  exact transport_retraction _ _ _ _ (homogeneousPLFamilyOrbitInclusion_square F) r hi H

end Smoothability.TopologicalHomeomorphismFamily
