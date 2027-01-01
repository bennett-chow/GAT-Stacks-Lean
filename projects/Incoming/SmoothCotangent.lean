/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of cotangent spaces and differential fibers.
-/
import CanonicalOrder
import Mathlib.RingTheory.Smooth.Field

/-! # Cotangent space at a smooth point

The residue field is an essentially finite type extension of the
perfect field ℂ. Its formal smoothness gives injectivity at the left
of the conormal sequence for the residue map.
-/

open IsLocalRing KaehlerDifferential
open scoped TensorProduct

namespace MMPCheck.Projective

/-- At a formally smooth local ℂ-algebra essentially of finite type,
the cotangent space injects into the fiber of the differential module. -/
theorem smooth_cotangent_injective (A : Type) [CommRing A] [IsLocalRing A] [Algebra ℂ A]
    [Algebra.FormallySmooth ℂ A] [Algebra.EssFiniteType ℂ A] :
    ∃ f : CotangentSpace A →ₗ[ResidueField A] (ResidueField A ⊗[A] Ω[A⁄ℂ]),
      Function.Injective f := by
  have : Algebra.EssFiniteType ℂ (ResidueField A) := .comp _ A _
  have : Algebra.FormallySmooth ℂ (ResidueField A) := .of_perfectField
  have hs : Function.Surjective (algebraMap A (ResidueField A)) := residue_surjective
  have hi : Function.Injective (kerCotangentToTensor ℂ A (ResidueField A)) :=
    (Algebra.FormallySmooth.kerCotangentToTensor_injective_iff (R := ℂ) hs).mpr inferInstance
  have hk : maximalIdeal A = RingHom.ker (algebraMap A (ResidueField A)) := by
    rw [ResidueField.algebraMap_eq, ker_residue]
  let e := Ideal.Cotangent.equivOfEq _ _ hk
  let g : CotangentSpace A →ₗ[A] (ResidueField A ⊗[A] Ω[A⁄ℂ]) :=
    (kerCotangentToTensor ℂ A (ResidueField A)).comp e.toLinearMap
  refine ⟨g.extendScalarsOfSurjective hs, ?_⟩
  intro x y h
  exact e.injective (hi h)

end MMPCheck.Projective
