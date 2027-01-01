/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialCutInputs

/-! # Product values on the normalized projective patch -/

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open DifferentialGeometry.PDE.RicciFlow Filter
open scoped Topology ContDiff

namespace MMPCheck.Projective

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Use the same affine denominator in every degree, before evaluating
the corresponding germs in the prescribed stalk. -/
theorem spatial_row_product : SpatialRowProduct 𝒜 := by
  intro M i m ε f hf h d n a b ha hb hab
  have eq : Away.isLocalizationElem hf hab =
      Away.isLocalizationElem hf ha * Away.isLocalizationElem hf hb := by
    apply val_injective
    simp only [Away.isLocalizationElem, val_mul, Away.val_mk, Localization.mk_mul]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    use 1
    simp [pow_add]
  simp only [nativeDiscProjValue, eq, map_mul]


end MMPCheck.Projective
end
