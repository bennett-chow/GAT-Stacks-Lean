import Continuation.KirbySiebenmannHomogeneousBar.All

/-! All three homogeneous orbit spaces recover the original composite diagonal-bar map. -/
noncomputable section
open CategoryTheory Smoothability.TopologicalHomeomorphismFamily

example (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    homogeneousPLFamilyOrbitInclusion F ≫ homogeneousOrbitForget F ≫
      (homogeneousOrbitIsoBar (simplicial F)).hom =
        (homogeneousOrbitIsoBar (plSimplicial F)).hom ≫ plBarInclusion F := by
  let L : homogeneousFullOrbits (plSimplicial F) ⟶ plBar F :=
    (homogeneousOrbitIsoBar (plSimplicial F)).hom
  let R : homogeneousFullOrbits (simplicial F) ⟶ topBar F :=
    (homogeneousOrbitIsoBar (simplicial F)).hom
  let A := homogeneousPLFamilyOrbitInclusion F
  let B := (homogeneousPLOrbitIsoActionBar F).hom
  have h₁ : homogeneousOrbitForget F ≫ R = B ≫ actionBarProjection F :=
    homogeneousOrbitForget_projection F
  have h₂ : A ≫ B = L ≫ plBarToActionBar F := homogeneousPLFamilyOrbitInclusion_square F
  change A ≫ homogeneousOrbitForget F ≫ R = L ≫ plBarInclusion F
  rw [h₁, ← Category.assoc, h₂, Category.assoc, plBarToActionBar_projection]
