/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted cotangent dimension bound for the chosen resolution.
-/
import SmoothCotangent
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.LocalRing.Module

/-! # Cotangent rank from rational differentials

The local module of differentials is finite projective and hence free.
Its dimension after extension to the residue field equals the dimension
after extension to the fraction field.
-/

open IsLocalRing TensorProduct
open scoped nonZeroDivisors
namespace MMPCheck.Projective

/-- The cotangent space at a smooth point has dimension bounded by the
dimension of rational differentials. The residue field need not be ℂ. -/
theorem smooth_dimension (A K : Type) [CommRing A] [IsLocalRing A] [IsDomain A]
    [Field K] [Algebra ℂ A] [Algebra ℂ K] [Algebra A K] [IsScalarTower ℂ A K]
    [IsFractionRing A K] [Algebra.FormallySmooth ℂ A] [Algebra.EssFiniteType ℂ A] :
    Module.finrank (ResidueField A) (CotangentSpace A) ≤
      Module.finrank K (KaehlerDifferential ℂ K) := by
  have : Module.Free A (KaehlerDifferential ℂ A) := Module.free_of_flat_of_isLocalRing
  obtain ⟨f, hf⟩ := smooth_cotangent_injective A
  calc
    _ ≤ Module.finrank (ResidueField A) (ResidueField A ⊗[A] KaehlerDifferential ℂ A) :=
      LinearMap.finrank_le_finrank_of_injective hf
    _ = Module.finrank A (KaehlerDifferential ℂ A) := Module.finrank_baseChange
    _ = _ := (Module.finrank_of_isLocalizedModule_of_free K A⁰
      (KaehlerDifferential.map ℂ ℂ A K)).symm

end MMPCheck.Projective
