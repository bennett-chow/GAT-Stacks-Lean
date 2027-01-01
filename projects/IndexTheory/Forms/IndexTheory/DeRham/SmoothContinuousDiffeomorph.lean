import IndexTheory.DeRham.SmoothContinuousContractible

/-! # Transport of smooth-to-continuous homology comparison through diffeomorphisms

A diffeomorphism induces the actual smooth homology pushforward equivalence. Naturality of the
canonical comparison, and the corresponding continuous homology isomorphism, show that comparison
bijectivity is invariant under diffeomorphism. In particular a manifold diffeomorphic to a
smoothly contractible manifold, or to a star-shaped open set, has a bijective comparison in every
degree. No global comparison theorem is assumed.
-/

noncomputable section

open Manifold CategoryTheory
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

section SmoothHomology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- The actual smooth homology pushforward of a diffeomorphism is a linear equivalence. -/
def smoothHomologyEquivOfDiffeomorph (Φ : M ≃ₘ⟮I, J⟯ N) (k : ℕ) :
    smoothSingularHomology I M k ≃ₗ[ℝ] smoothSingularHomology J N k where
  toFun := smoothHomologyMap Φ Φ.contMDiff k
  invFun := smoothHomologyMap Φ.symm Φ.symm.contMDiff k
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv z := by
    rw [smoothHomologyMap_comp]
    have hm : smoothHomologyMap (Φ.symm ∘ Φ) (Φ.symm.contMDiff.comp Φ.contMDiff) k =
        smoothHomologyMap (I := I) id contMDiff_id k := by
      congr 1
      exact funext Φ.symm_apply_apply
    rw [hm, smoothHomologyMap_id]
  right_inv z := by
    rw [smoothHomologyMap_comp]
    have hm : smoothHomologyMap (Φ ∘ Φ.symm) (Φ.contMDiff.comp Φ.symm.contMDiff) k =
        smoothHomologyMap (I := J) id contMDiff_id k := by
      congr 1
      exact funext Φ.apply_symm_apply
    rw [hm, smoothHomologyMap_id]

@[simp]
theorem smoothHomologyEquivOfDiffeomorph_apply (Φ : M ≃ₘ⟮I, J⟯ N) (k : ℕ)
    (z : smoothSingularHomology I M k) :
    smoothHomologyEquivOfDiffeomorph Φ k z = smoothHomologyMap Φ Φ.contMDiff k z := rfl

@[simp]
theorem smoothHomologyEquivOfDiffeomorph_symm_apply (Φ : M ≃ₘ⟮I, J⟯ N) (k : ℕ)
    (z : smoothSingularHomology J N k) :
    (smoothHomologyEquivOfDiffeomorph Φ k).symm z =
      smoothHomologyMap Φ.symm Φ.symm.contMDiff k z := rfl

end SmoothHomology

section Comparison

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type u} [TopologicalSpace N] [ChartedSpace G N]

/-- Bijectivity of the actual comparison map is invariant under diffeomorphism. -/
theorem smoothToSingularHomologyMap_bijective_iff_of_diffeomorph
    (Φ : M ≃ₘ⟮I, J⟯ N) (k : ℕ) :
    Function.Bijective (smoothToSingularHomologyMap (I := I) (M := M) k) ↔
      Function.Bijective (smoothToSingularHomologyMap (I := J) (M := N) k) := by
  let C := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℝ) k).obj
    (ModuleCat.of ℝ (ULift.{u} ℝ))
  let φ : TopCat.of M ⟶ TopCat.of N :=
    TopCat.ofHom (⟨Φ, Φ.contMDiff.continuous⟩ : C(M, N))
  have : IsIso φ := by
    change IsIso (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) Φ.toHomeomorph).hom
    infer_instance
  have hC : Function.Bijective (C.map φ : _ → _) :=
    (ConcreteCategory.isIso_iff_bijective (C.map φ)).mp inferInstance
  let S := smoothHomologyEquivOfDiffeomorph Φ k
  have hnat : (smoothToSingularHomologyMap (I := J) (M := N) k) ∘ S =
      (C.map φ) ∘ (smoothToSingularHomologyMap (I := I) (M := M) k) :=
    funext (smoothToSingularHomologyMap_natural Φ Φ.contMDiff k)
  calc
    Function.Bijective (smoothToSingularHomologyMap (I := I) (M := M) k) ↔
        Function.Bijective ((C.map φ) ∘
          (smoothToSingularHomologyMap (I := I) (M := M) k)) :=
      (Function.Bijective.of_comp_iff' hC _).symm
    _ ↔ Function.Bijective ((smoothToSingularHomologyMap (I := J) (M := N) k) ∘ S) := by
      rw [hnat]
    _ ↔ Function.Bijective (smoothToSingularHomologyMap (I := J) (M := N) k) :=
      Function.Bijective.of_comp_iff _ S.bijective

/-- A diffeomorphic image of a specified smooth contraction has bijective homology comparison. -/
theorem smoothToSingularHomologyMap_bijective_of_diffeomorph_contraction
    (Φ : M ≃ₘ⟮I, J⟯ N) {c : M} {T : ℝ × M → M}
    (hT : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ T)
    (h0 : ∀ x, T (0, x) = c) (h1 : ∀ x, T (1, x) = x) (k : ℕ) :
    Function.Bijective (smoothToSingularHomologyMap (I := J) (M := N) k) :=
  (smoothToSingularHomologyMap_bijective_iff_of_diffeomorph Φ k).mp
    (smoothToSingularHomologyMap_bijective_of_contraction hT h0 h1 k)

end Comparison

section StarShapedChart

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : TopologicalSpace.Opens E} {c : E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type u} [TopologicalSpace N] [ChartedSpace G N]

/-- A chart image parametrized diffeomorphically by a star-shaped open set has bijective
smooth-to-continuous homology comparison in every degree. -/
theorem smoothToSingularHomologyMap_bijective_of_diffeomorph_starConvex
    (Φ : U ≃ₘ⟮𝓘(ℝ, E), J⟯ N) (hU : StarConvex ℝ c (U : Set E)) (hc : c ∈ U) (k : ℕ) :
    Function.Bijective (smoothToSingularHomologyMap (I := J) (M := N) k) :=
  (smoothToSingularHomologyMap_bijective_iff_of_diffeomorph Φ k).mp
    (smoothToSingularHomologyMap_bijective_of_starConvex hU hc k)

end StarShapedChart

end IndexTheory.DeRham
