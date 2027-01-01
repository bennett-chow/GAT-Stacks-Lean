/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu connected-fiber argument.
-/
import RelativeProjective

/-! # The coordinate locus as the closed fiber of a point closure -/

noncomputable section

open Set AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

namespace MMPCheck

attribute [local instance] MvPolynomial.gradedAlgebra

variable {ι R : Type} [CommRing R]

/-- At least one coordinate function is outside any relevant homogeneous prime. -/
theorem coordinate_not_mem (P : ProjectiveSpectrum (homogeneousSubmodule ι R)) :
    ∃ i, X i ∉ P.asHomogeneousIdeal := by
  by_contra! h
  apply P.not_irrelevant_le
  change (HomogeneousIdeal.irrelevant (homogeneousSubmodule ι R)).toIdeal ≤
    P.asHomogeneousIdeal.toIdeal
  rw [← vars_eq_irrelevant]
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact h i

private theorem scalar_fraction (b : ι) (r : R)
    (hp : C r * X b ∈ homogeneousSubmodule ι R 1) :
    Away.isLocalizationElem (𝒜 := homogeneousSubmodule ι R) (isHomogeneous_X R b) hp =
      fromZeroRingHom (homogeneousSubmodule ι R) _ (relativeConstants ι R r) := by
  apply val_injective
  let B := (⟨(X b : MvPolynomial ι R) ^ 1, 1, rfl⟩ : Submonoid.powers (X b))
  change Localization.mk ((C r * X b) ^ 1) B = Localization.mk (C r) 1
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp [B, mul_comm]⟩

/-- The actual structure morphism contracts a homogeneous prime to
the elements of R whose constant polynomials lie in that prime. -/
theorem relativeBase_mem (P : ↑(Proj (homogeneousSubmodule ι R))) (r : R) :
    r ∈ (relativeBase ι R P).asIdeal ↔ C r ∈ P.asHomogeneousIdeal := by
  obtain ⟨b, hb⟩ := coordinate_not_mem P
  have hX : X b ∈ homogeneousSubmodule ι R 1 := isHomogeneous_X R b
  let j := Proj.awayι (homogeneousSubmodule ι R) (X b) hX Nat.one_pos
  have hj : P ∈ range j := by
    change P ∈ j.opensRange
    rw [show j.opensRange = _ from Proj.opensRange_awayι
      (homogeneousSubmodule ι R) (X b) hX Nat.one_pos]
    exact hb
  obtain ⟨z, rfl⟩ := hj
  have hp : C r * X b ∈ homogeneousSubmodule ι R 1 := (isHomogeneous_X R b).C_mul r
  have h : z ∈ j ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule ι R) (C r * X b) ↔
      r ∉ (relativeBase ι R (j z)).asIdeal := by
    rw [← Scheme.Hom.comp_apply]
    unfold relativeBase j
    rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
      Proj.awayι_preimage_basicOpen (𝒜 := homogeneousSubmodule ι R)
        hX Nat.one_pos hp Nat.one_pos]
    erw [scalar_fraction b r hp]
    rfl
  rw [Scheme.Hom.mem_preimage, Proj.mem_basicOpen] at h
  have e : C r * X b ∈ (j z).asHomogeneousIdeal ↔ C r ∈ (j z).asHomogeneousIdeal :=
    (j z).isPrime.mul_mem_iff_mem_or_mem.trans (or_iff_left hb)
  exact (not_iff_not.mp h).symm.trans e

/-- Identify the closed fiber used in the algebraic argument at a
generic image point with precisely the stated homogeneous relations. -/
theorem coordinateFiber_eq (a : ι → R)
    (P : ↑(Proj (homogeneousSubmodule ι R))) (hP : P.asHomogeneousIdeal = genericRelations a)
    (x : PrimeSpectrum R) (hx : x.asIdeal.IsMaximal) :
    coordinateFiber a x.asIdeal = closure ({P} : Set (Proj (homogeneousSubmodule ι R))) ∩
      (relativeBase ι R ⁻¹' {x}) := by
  let P' : ProjectiveSpectrum (homogeneousSubmodule ι R) := P
  have e : closure ({P'} : Set (ProjectiveSpectrum (homogeneousSubmodule ι R))) =
      ProjectiveSpectrum.zeroLocus (homogeneousSubmodule ι R)
        (genericRelations a : Set (MvPolynomial ι R)) := by
    have e' : P'.asHomogeneousIdeal = genericRelations a := hP
    rw [← ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure,
      ProjectiveSpectrum.vanishingIdeal_singleton, e']
  ext Q
  change Q ∈ coordinateFiber a x.asIdeal ↔
    Q ∈ closure ({P'} : Set (ProjectiveSpectrum (homogeneousSubmodule ι R))) ∧
    relativeBase ι R Q = x
  rw [coordinate_equations, e]
  refine and_congr Iff.rfl ?_
  rw [Ideal.map_le_iff_le_comap]
  have eq : Q.asHomogeneousIdeal.toIdeal.comap C = (relativeBase ι R Q).asIdeal :=
    Ideal.ext fun r => (relativeBase_mem Q r).symm
  rw [eq]
  change x.asIdeal ≤ (relativeBase ι R Q).asIdeal ↔ relativeBase ι R Q = x
  constructor
  · intro h
    exact PrimeSpectrum.ext (hx.eq_of_le (relativeBase ι R Q).isPrime.ne_top h).symm
  · intro h
    rw [h]

end MMPCheck

end
