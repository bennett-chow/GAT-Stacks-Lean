import Continuation.KirbySiebenmannOrbitComparisonHomotopy.Section

/-! A simplicial homotopy retraction for the original inclusion EH/H → EG/H. -/
noncomputable section
open CategoryTheory CartesianMonoidalCategory MonoidalCategory SSet
open scoped Simplicial
namespace Smoothability.TopologicalHomeomorphismFamily
variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]

private def joinedFrameHomotopy :
    SSet.Homotopy (snd _ _ ≫ joinedPLSection F) (𝟙 (joinedFrameSpace F)) where
  h := lift ((fst _ _ ▷ Δ[1]) ≫ (homogeneousContraction (simplicial F)).h) (fst _ _ ≫ snd _ _)
  h₀ := by
    change ι₀ ≫ lift _ _ = snd _ _ ≫ joinedPLSection F
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, ι₀_comp_assoc, SSet.Homotopy.h₀, SSet.comp_const,
        joinedPLSection]
      rfl
    · simp [joinedPLSection]
  h₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp
  rel := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro z
    exact False.elim z.1.2

/-- The original comparison has a simplicial retraction and a cylinder from its
other composite to the identity. -/
theorem homogeneousPLFamilyOrbitInclusion_homotopyEquivalence :
    ∃ r : topHomogeneousPLOrbits F ⟶ homogeneousFullOrbits (plSimplicial F),
      homogeneousPLFamilyOrbitInclusion F ≫ r = 𝟙 _ ∧
        Nonempty (SSet.Homotopy (r ≫ homogeneousPLFamilyOrbitInclusion F) (𝟙 _)) := by
  obtain ⟨s, hs, hp⟩ := exists_joined_relative_section F
  let r := s ≫ snd _ _
  have hr : homogeneousPLFamilyOrbitInclusion F ≫ r = 𝟙 _ := by
    change _ ≫ s ≫ snd _ _ = _
    rw [← Category.assoc, hs, joinedPLSection_snd]
  refine ⟨r, hr, ⟨?_⟩⟩
  refine {
    h := (s ▷ Δ[1]) ≫ (joinedFrameHomotopy F).h ≫ joinedFrameProjection F
    h₀ := ?_
    h₁ := ?_
    rel := ?_ }
  · rw [← Category.assoc, ι₀_comp, Category.assoc,
      ← Category.assoc (ι₀ : joinedFrameSpace F ⟶ _) _ _, SSet.Homotopy.h₀,
      Category.assoc, joinedPLSection_projection]
    exact (Category.assoc _ _ _).symm
  · change ι₁ ≫ (s ▷ Δ[1]) ≫ (joinedFrameHomotopy F).h ≫ _ = 𝟙 _
    rw [← Category.assoc, ι₁_comp, Category.assoc,
      ← Category.assoc (ι₁ : joinedFrameSpace F ⟶ _) _ _, SSet.Homotopy.h₁, Category.id_comp, hp]
  · apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro z
    exact False.elim z.1.2

end Smoothability.TopologicalHomeomorphismFamily
