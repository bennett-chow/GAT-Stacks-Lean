/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted adaptation of Peng Lu's NativeDiscProjSpan, NativeDiscProjCover,
NativeDiscMarkingPointgrading and NativeDiscMarkingPointpatchring in #2176.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Generators for the actual quotient ring of a projective chart

Keep the degree-zero constants and all n+1 ratios, including the constant
one at the denominator. Only the ring calculations from #2176 are needed.
-/

noncomputable section

open HomogeneousLocalization

namespace MMPCheck.Projective

-- The proof of native_disc_proj_span, isolated from the analytic import graph.
private lemma ratio_span {σ : Type*} {A : Type} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {ι : Type*} [Finite ι] (v : ι → A) (h : ∀ i, v i ∈ 𝒜 1)
    (hv : Algebra.adjoin (𝒜 0) (Set.range v) = ⊤) (i : ι) :
    Algebra.adjoin (𝒜 0) (Set.range fun j => Away.isLocalizationElem (h i) (h j)) = ⊤ := by
  let := Fintype.ofFinite ι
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

open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The grading used by the proposed projective base and the incoming theorem. -/
abbrev polynomialGrading (n : ℕ) := homogeneousSubmodule (Fin (n + 1)) ℂ

/-- Match the degree-zero map in projectiveBase and nativeDiscPointConstants. -/
def degreeZeroConstants (n : ℕ) : ℂ →+* ↥(polynomialGrading n 0) where
  toFun z := ⟨C z, by apply isHomogeneous_C⟩
  map_one' := Subtype.ext (map_one C)
  map_zero' := Subtype.ext (map_zero C)
  map_add' a b := Subtype.ext (map_add C a b)
  map_mul' a b := Subtype.ext (map_mul C a b)

/-- The standard variables generate in degree one. -/
theorem variables_generate (n : ℕ) :
    Algebra.adjoin (polynomialGrading n 0)
      (Set.range (X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ)) = ⊤ := by
  let S := Algebra.adjoin (polynomialGrading n 0)
    (Set.range (X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ))
  refine top_unique fun p hp => ?_
  clear hp
  induction p using MvPolynomial.induction_on with
  | C z => exact S.algebraMap_mem (degreeZeroConstants n z)
  | add p q hp hq => exact S.add_mem hp hq
  | mul_X p i hp => exact S.mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))

private lemma constants_surjective (n : ℕ) : Function.Surjective (degreeZeroConstants n) := by
  intro z
  have hz : z.val.totalDegree = 0 :=
    (totalDegree_zero_iff_isHomogeneous (Fin (n + 1))).mpr z.property
  exact ⟨z.val.coeff 0, Subtype.ext (totalDegree_eq_zero_iff_eq_C.mp hz).symm⟩

variable {n : ℕ}

/-- Degree-zero homogeneous localization on the chart where X b is nonzero. -/
abbrev RatioRing (b : Fin (n + 1)) := Away (polynomialGrading n) (X b)

/-- The complex scalar action is the one induced by the degree-zero base map. -/
abbrev ratioAlgebra (b : Fin (n + 1)) : Algebra ℂ (RatioRing b) :=
  ((algebraMap (polynomialGrading n 0) (RatioRing b)).comp (degreeZeroConstants n)).toAlgebra

attribute [local instance] ratioAlgebra

/-- The actual homogeneous fraction X i / X b. -/
abbrev ratio (b i : Fin (n + 1)) : RatioRing b :=
  Away.isLocalizationElem (𝒜 := polynomialGrading n) (isHomogeneous_X ℂ b) (isHomogeneous_X ℂ i)

private lemma ratio_one {σ : Type*} {A : Type} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {f : A} (hf : f ∈ 𝒜 1) :
    Away.isLocalizationElem hf hf = 1 := by
  apply val_injective
  simp only [Away.isLocalizationElem, Away.val_mk, val_one, pow_one]
  exact Localization.mk_self ⟨f, _⟩

/-- Keep the denominator coordinate in the presentation. -/
theorem ratio_self (b : Fin (n + 1)) : ratio b b = 1 :=
  ratio_one (polynomialGrading n) (isHomogeneous_X ℂ b)

/-- The sections used as affine coordinates after taking the closed subscheme. -/
abbrev quotientRatio (b : Fin (n + 1)) (I : Ideal (RatioRing b)) (i : Fin (n + 1)) :
    RatioRing b ⧸ I :=
  Ideal.Quotient.mk I (ratio b i)

/-- On the whole affine chart, including an empty one, the coordinate
functions give a surjection of complex algebras. -/
theorem quotient_ratio_surjective (b : Fin (n + 1)) (I : Ideal (RatioRing b)) :
    Function.Surjective (aeval (R := ℂ) (quotientRatio b I)) := by
  have hgen : Algebra.adjoin (polynomialGrading n 0) (Set.range (ratio b)) = ⊤ :=
    ratio_span (polynomialGrading n) X (isHomogeneous_X ℂ) (variables_generate n) b
  intro z
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hy : y ∈ Algebra.adjoin (polynomialGrading n 0) (Set.range (ratio b)) :=
    hgen.symm ▸ Algebra.mem_top
  induction hy using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    exact ⟨X i, aeval_X _ _⟩
  | algebraMap r =>
    obtain ⟨c, rfl⟩ := constants_surjective n r
    exact ⟨C c, aeval_C _ _⟩
  | add a d _ _ ha hd =>
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, hq⟩ := hd
    exact ⟨p + q, by rw [map_add, hp, hq, map_add]⟩
  | mul a d _ _ ha hd =>
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, hq⟩ := hd
    exact ⟨p * q, by rw [map_mul, hp, hq, map_mul]⟩

end MMPCheck.Projective
end
