/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGraphImmersion

/-! # Degree-one ratios in the homogeneous localization -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- In degree one, the individual ratios generate the entire
degree-zero homogeneous localization on each coordinate chart. -/
def nativeDiscProjSpanContract : Prop :=
  ∀ {ι : Type*} [Fintype ι] (v : ι → A) (h : ∀ i, v i ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ i, Algebra.adjoin (𝒜 0) (Set.range fun j => Away.isLocalizationElem (h i) (h j)) = ⊤

/-- Total degree equals the denominator exponent, so every
homogeneous spanning monomial is a product of individual ratios. -/
theorem native_disc_proj_span : nativeDiscProjSpanContract 𝒜 := by
  intro ι _ v h hv i
  rw [← top_le_iff]
  change ⊤ ≤ (Algebra.adjoin (𝒜 0) _).toSubmodule
  rw [← Away.span_mk_prod_pow_eq_top (h i) v hv (fun _ => 1) h, Submodule.span_le]
  rintro _ ⟨a, ai, ha, rfl⟩
  have hs : ∑ j, ai j = a := by simpa [smul_eq_mul] using ha
  have he : Away.mk 𝒜 (h i) a (∏ j, v j ^ ai j)
      (ha ▸ SetLike.prod_pow_mem_graded _ _ _ _ fun j _ => h j) =
      ∏ j, Away.isLocalizationElem (h i) (h j) ^ ai j := by
    apply (show Function.Injective (algebraMap (Away 𝒜 (v i)) (Localization.Away (v i)))
      from val_injective _)
    simp only [map_pow, map_prod]
    simp only [HomogeneousLocalization.algebraMap_apply, Away.isLocalizationElem, Away.val_mk,
      Localization.mk_pow, Localization.mk_prod, pow_one]
    congr 1
    apply Subtype.ext
    simp [SubmonoidClass.coe_finsetProd, Finset.prod_pow_eq_pow_sum, hs]
  rw [he]
  change _ ∈ Algebra.adjoin (𝒜 0) (Set.range fun j => Away.isLocalizationElem (h i) (h j))
  apply prod_mem
  intro j _
  apply pow_mem
  exact Algebra.subset_adjoin ⟨j, rfl⟩

end DifferentialGeometry.PDE.RicciFlow
end
