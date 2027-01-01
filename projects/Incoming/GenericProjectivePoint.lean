/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu connected-fiber argument.
-/
import ChartPoint
import CoordinateClosure

/-! # Lifting the generic point across the coefficient map

Take the affine chart of the projective point determined by any nonzero
coordinate. The ratios on this chart are elements of the fraction field
of the local ring. Evaluate the relative chart at these same ratios, then
clear denominators to identify its homogeneous prime.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

namespace MMPCheck

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k R K ι : Type} [CommRing k] [CommRing R] [Field K]
    (e : k →+* R) (φ : R →+* K)

private theorem chartEvaluation_comp (b : ι)
    (α : Away (homogeneousSubmodule ι k) (X b) →+* K)
    (hα : α.comp (chartScalar b) = φ.comp e)
    (u : ι → K) (hu : u = fun i => α (chartRatio k b i))
    (hf : eval₂Hom φ u (polynomialCoefficients ι e (X b)) = 1) :
    (chartEvaluation φ u _ hf).comp (Away.map (polynomialCoefficients ι e) (X b)) = α := by
  apply RingHom.ext
  intro z
  have hX : X b ∈ homogeneousSubmodule ι k 1 := isHomogeneous_X k b
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (homogeneousSubmodule ι k) hX z
  rw [RingHom.comp_apply, Away.map_mk, chartEvaluation_mk,
    chartRatio_fraction, hom_eval₂, hα, ← hu]
  exact eval₂Hom_map_hom e u φ p

/-- A field-valued projective point is represented on a standard affine chart. -/
theorem point_chart (y : Spec (CommRingCat.of K) ⟶ Proj (homogeneousSubmodule ι k))
    (hy : y ≫ relativeBase ι k =
      Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom e)) :
    ∃ (b : ι) (α : Away (homogeneousSubmodule ι k) (X b) →+* K),
      Spec.map (CommRingCat.ofHom α) ≫
        Proj.awayι (homogeneousSubmodule ι k) (X b) (isHomogeneous_X k b) Nat.one_pos = y ∧
      α.comp (chartScalar b) = φ.comp e := by
  obtain ⟨b, hb⟩ := coordinate_not_mem (y (IsLocalRing.closedPoint K))
  have hX : X b ∈ homogeneousSubmodule ι k 1 := isHomogeneous_X k b
  let j := Proj.awayι (homogeneousSubmodule ι k) (X b) hX Nat.one_pos
  have h : Set.range y ⊆ j.opensRange := by
    unfold j
    rw [Proj.opensRange_awayι]
    rintro _ ⟨x, rfl⟩
    have hx : x = IsLocalRing.closedPoint K :=
      Subsingleton.elim (α := PrimeSpectrum K) x _
    rw [hx]
    exact hb
  let α := (Spec.preimage (IsOpenImmersion.lift j y h)).hom
  have eq : Spec.map (CommRingCat.ofHom α) ≫ j = y := by
    rw [show CommRingCat.ofHom α = _ from CommRingCat.ofHom_hom _, Spec.map_preimage]
    exact IsOpenImmersion.lift_fac j y h
  refine ⟨b, α, eq, ?_⟩
  rw [← eq, relativeBase, Category.assoc] at hy
  unfold j at hy
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp,
    ← Spec.map_comp] at hy
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective hy)

/-- The relative projective point agrees with the given point and base
as scheme morphisms. Its underlying homogeneous prime consists exactly
of the relations of a tuple over the domain. -/
theorem generic_projective_point [Finite ι] [IsDomain R] [Algebra R K] [IsFractionRing R K]
    (y : Spec (CommRingCat.of K) ⟶ Proj (homogeneousSubmodule ι k))
    (hy : y ≫ relativeBase ι k =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ Spec.map (CommRingCat.ofHom e)) :
    ∃ (ζ : Spec (CommRingCat.of K) ⟶ Proj (homogeneousSubmodule ι R)) (a : ι → R),
      ζ ≫ coefficientProjection ι e = y ∧
      ζ ≫ relativeBase ι R = Spec.map (CommRingCat.ofHom (algebraMap R K)) ∧
      (ζ (IsLocalRing.closedPoint K)).asHomogeneousIdeal = genericRelations a := by
  let φ := algebraMap R K
  obtain ⟨b, α, eq, hα⟩ := point_chart e φ y hy
  let u := fun i => α (chartRatio k b i)
  let F := polynomialCoefficients ι e
  have hf : eval₂Hom φ u (F (X b)) = 1 := by
    change eval₂Hom φ u (MvPolynomial.map e (X b)) = 1
    rw [MvPolynomial.map_X, eval₂Hom_X']
    exact (congrArg α (chartRatio_self b)).trans α.map_one
  have hX : X b ∈ homogeneousSubmodule ι k 1 := isHomogeneous_X k b
  have hf' : F (X b) ∈ homogeneousSubmodule ι R 1 := F.map_mem hX
  let ζ := chartPoint φ u (F (X b)) hf hf'
  obtain ⟨a, ha⟩ := clear_coordinates u (ζ (IsLocalRing.closedPoint K)).asHomogeneousIdeal
    (fun hp => chartPoint_mem φ u _ hf hf' hp)
  refine ⟨ζ, a, ?_, chartPoint_base φ u _ hf hf', ha⟩
  unfold ζ chartPoint coefficientProjection
  rw [Category.assoc, Proj.awayι_comp_map F _ Nat.one_pos (X b) hX,
    ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    chartEvaluation_comp e φ b α hα u rfl hf]
  exact eq

end MMPCheck

end
