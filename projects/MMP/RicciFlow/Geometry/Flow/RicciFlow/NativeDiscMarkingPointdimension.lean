/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurvature
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Ideal.HasGoingUp

/-! # Function field dimension from the resolution parameters -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DifferentialGeometry.PDE.RicciFlow

/-- The embedding dimension bound at the actual resolution points. -/
def nativeDiscPointDimension {M : Scheme.{0}} {Y : Type*} (m : Y → M) (n : ℕ) : Prop :=
  ∀ y : Y, ∃ t : Fin n → M.presheaf.stalk (m y),
    IsLocalRing.maximalIdeal (M.presheaf.stalk (m y)) = Ideal.span (Set.range t)

/-- Bound transcendence degree over the actual complex scalar map of the source by
the number of parameters at the closed points of a birational model. -/
def nativeDiscMarkingPointdimensionContract : Prop :=
  ∀ {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X] (p : M ⟶ X)
    (s : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType (p ≫ s)]
    (O : X.Opens), Nonempty O → IsIso (p ∣_ O) →
    ∀ {Y : Type*} (m : Y → M) (n : ℕ),
    (∀ t : M, IsClosed {t} → t ∈ Set.range m) →
    nativeDiscPointDimension m n →
    let b := nativeDiscPointScalars s
    letI : Algebra ℂ X.functionField :=
      ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp b).toAlgebra
    Algebra.trdeg ℂ X.functionField ≤ ↑n

open scoped ENat

private lemma parameters_dim {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {n : ℕ} (t : Fin n → R) (ht : IsLocalRing.maximalIdeal R = Ideal.span (Set.range t)) :
    ringKrullDim R ≤ n := by
  classical
  let S := Finset.univ.image t
  have he : IsLocalRing.maximalIdeal R = Ideal.span (S : Set R) := by simpa [S] using ht
  have hn : Ideal.span (S : Set R) ≠ ⊤ := he ▸ (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have hs : S.card ≤ n := Finset.card_image_le.trans (by simp)
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, he]
  have hd := Ideal.height_span_le_card_of_span_ne_top hn
  exact (WithBot.coe_le_coe.mpr hd).trans (by exact_mod_cast hs)

private lemma normalization_dim {A : Type} [CommRing A] [IsDomain A]
    [Algebra ℂ A] [Algebra.FiniteType ℂ A] (n : ℕ) (hd : ringKrullDim A ≤ n) :
    Algebra.trdeg ℂ A ≤ ↑n := by
  obtain ⟨k, f, hi, hint⟩ := exists_integral_inj_algHom_of_fg ℂ A
  let P := MvPolynomial (Fin k) ℂ
  let : Algebra P A := f.toRingHom.toAlgebra
  have : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).mpr hi
  have : Algebra.IsIntegral P A := ⟨hint⟩
  have : IsScalarTower ℂ P A := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  have hp : (k : WithBot ℕ∞) ≤ ringKrullDim P := by
    unfold P
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
    simp
  obtain ⟨l, hl⟩ := Order.le_krullDim_iff.mp hp
  obtain ⟨⟨Q, hQ, hq⟩⟩ := (inferInstance : Nonempty (Ideal.primesOver l.head.asIdeal A))
  obtain ⟨L, e, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q
  have hk : k ≤ n := by
    have h : (L.length : WithBot ℕ∞) ≤ n := (Order.LTSeries.length_le_krullDim L).trans hd
    rw [e, hl] at h
    exact_mod_cast h
  rw [← trdeg_add_eq ℂ P (A := A), trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic P A),
    add_zero]
  simpa [P] using (show (k : Cardinal.{0}) ≤ n from by exact_mod_cast hk)

private lemma affine_dim (M : Scheme.{0}) [IsLocallyNoetherian M] [JacobsonSpace M]
    {Y : Type*} (m : Y → M) (n : ℕ) (hc : ∀ t : M, IsClosed {t} → t ∈ Set.range m)
    (ht : nativeDiscPointDimension m n) (V : M.Opens) (hv : IsAffineOpen V) :
    ringKrullDim Γ(M, V) ≤ n := by
  apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
  intro P hP
  let q : PrimeSpectrum Γ(M, V) := ⟨P, hP.isPrime⟩
  let g : V ≃ₜ PrimeSpectrum Γ(M, V) := hv.isoSpec.hom.homeomorph
  let t := g.symm q
  have hy : hv.primeIdealOf t = q := g.apply_symm_apply q
  have hcl : IsClosed {t.val} := by
    change t ∈ (Subtype.val : V → M) ⁻¹' closedPoints M
    rw [V.isOpenEmbedding'.preimage_closedPoints]
    change IsClosed {g.symm q}
    rw [← Set.image_singleton]
    exact g.symm.isClosedMap _ (q.isClosed_singleton_iff_isMaximal.mpr hP)
  let := M.presheaf.algebra_section_stalk t
  have : IsLocalization.AtPrime (M.presheaf.stalk t.val) P := by
    have h := hv.isLocalization_stalk t
    rw [hy] at h
    exact h
  rw [← IsLocalization.AtPrime.ringKrullDim_eq_height P (M.presheaf.stalk t.val)]
  obtain ⟨y, he⟩ := hc t.val hcl
  rw [← he]
  obtain ⟨a, ha⟩ := ht y
  exact parameters_dim a ha

/-- A nonempty affine of the model suffices. The global scalar acts by restriction,
and the generic stalk isomorphism takes this action to that on the source. -/
theorem native_disc_marking_pointdimension : nativeDiscMarkingPointdimensionContract := by
  intro M X _ _ p s _ O hO hi Y m n hc ht b
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp b).toAlgebra
  obtain ⟨V, hv, hx, -⟩ :=
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (genericPoint M))
  have : Nonempty V := ⟨⟨genericPoint M, hx⟩⟩
  have := LocallyOfFiniteType.isLocallyNoetherian (p ≫ s)
  have := LocallyOfFiniteType.jacobsonSpace (p ≫ s)
  let r := (p.appLE ⊤ V (by simp)).hom.comp b
  let : Algebra ℂ Γ(M, V) := r.toAlgebra
  have : Algebra.FiniteType ℂ Γ(M, V) := by
    have hf := (p ≫ s).finiteType_appLE (isAffineOpen_top _) hv (by simp)
    have hg := RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv).surjective
    exact hf.comp hg
  have hd := normalization_dim n (affine_dim M m n hc ht V hv)
  let : Algebra ℂ M.functionField := ((M.germToFunctionField V).hom.comp r).toAlgebra
  have : IsScalarTower ℂ Γ(M, V) M.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hfrac := functionField_isFractionRing_of_isAffineOpen M V hv
  have hM : Algebra.trdeg ℂ M.functionField ≤ ↑n := by
    rw [← trdeg_add_eq ℂ Γ(M, V), trdeg_eq_zero_iff.mpr hfrac.isAlgebraic, add_zero]
    exact hd
  obtain ⟨e, he⟩ := native_disc_graph_field p O hO hi
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, by simp⟩⟩
  let g : X.functionField →ₐ[ℂ] M.functionField :=
    { e.symm.toRingHom with
      commutes' := fun a => by
        apply e.injective
        exact (e.apply_symm_apply _).trans (he ⊤ V (by simp) (b a)).symm }
  exact (trdeg_le_of_injective g e.symm.injective).trans hM

end DifferentialGeometry.PDE.RicciFlow
end
