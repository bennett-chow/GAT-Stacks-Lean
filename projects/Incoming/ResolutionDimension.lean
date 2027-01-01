/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted input comparison. The affine scalar argument follows Peng Lu's
function_height in NativeDiscMarkingPointheight. The dense open argument
is from NativeDiscMarkingPointstalks. Both are from the #2176 handoff.
-/
import DivisorParameters
import ResolutionOpen
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! # Cotangent dimension before the divisor-parameter input

In this direction the regularity at the closed points of the given smooth
resolution is available. Finite type supplies finite transcendence degree
without assuming any local parameters on the resolution.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open DifferentialGeometry.PDE.RicciFlow

open private height_dimension from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalks
open private canonical_pullback from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcanonicalfield

namespace MMPCheck.Projective

local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X]

/-- One nonempty affine open gives a finite type algebra with fraction
field K(M). The scalar action is the one used in the incoming application. -/
theorem finite_height_of_finite_type (s : M ⟶ Sℂ) [LocallyOfFiniteType s] :
    ∃ k, nativeDiscPointHeight s k := by
  let x := genericPoint M
  obtain ⟨V, hv, hxV, _⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  let b := nativeDiscPointScalars s
  let r := M.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op
  let : Algebra ℂ Γ(M, V) := (r.hom.comp b).toAlgebra
  have : Algebra.FiniteType ℂ Γ(M, V) := by
    have hf := s.finiteType_appLE (isAffineOpen_top _) hv (by simp)
    have hg := RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv).surjective
    have h : r.hom.comp b =
        (s.appLE ⊤ V (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom := by
      rfl
    change RingHom.FiniteType (r.hom.comp b)
    rw [h]
    exact hf.comp hg
  let : Algebra ℂ M.functionField :=
    ((M.presheaf.germ ⊤ (genericPoint M) (by simp)).hom.comp b).toAlgebra
  have : IsScalarTower ℂ Γ(M, V) M.functionField := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    change M.presheaf.germ ⊤ (genericPoint M) _ (b a) =
      M.germToFunctionField V (r (b a))
    unfold Scheme.germToFunctionField r
    rw [M.presheaf.germ_res_apply]
  have hfrac := functionField_isFractionRing_of_isAffineOpen M V hv
  have hd : Algebra.trdeg ℂ M.functionField < Cardinal.aleph0 := by
    rw [← trdeg_add_eq ℂ Γ(M, V), trdeg_eq_zero_iff.mpr hfrac.isAlgebraic, add_zero]
    exact trdeg_lt_aleph0_of_finiteType
  exact ⟨_, (Cardinal.cast_toNat_of_lt_aleph0 hd).symm⟩

/-- Determine the closed-point cotangent rank from the dimension of the
original source and the birational resolution, before choosing any parameters. -/
theorem resolution_cotangent_rank (p : M ⟶ X) (s : M ⟶ Sℂ) (r : X ⟶ Sℂ)
    [LocallyOfFiniteType s] [LocallyOfFiniteType r] (hs : p ≫ r = s)
    (O : X.Opens) (hO : Nonempty O) (hi : IsIso (p ∣_ O))
    (n : ℕ) (hd : Order.krullDim X = n) (x : M) (hx : IsClosed {x})
    (hr : IsRegularLocalRing (M.presheaf.stalk x)) :
    Module.finrank (IsLocalRing.ResidueField (M.presheaf.stalk x))
      (IsLocalRing.CotangentSpace (M.presheaf.stalk x)) = n := by
  obtain ⟨e, he⟩ := canonical_pullback p O hO hi
  obtain ⟨k, hk⟩ := finite_height_of_finite_type s
  have hX := (native_disc_marking_pointheight s k hk).2 p r hs e he
  have heq : k = n := by exact_mod_cast (height_dimension r k hX).symm.trans hd
  subst k
  have hdim := (native_disc_marking_pointheight s n hk).1 x hx
  have ht := (IsRegularLocalRing.iff_finrank_cotangentSpace _).mp hr
  exact_mod_cast ht.trans hdim

/-- Recover both inputs to the first conjunct of LinearContract. The geometric
data here are regularity and independent local equations for the actual primes,
together with the isomorphism-locus equivalence tested on over-base points. -/
theorem resolution_inputs (p : M ⟶ X) (s : M ⟶ Sℂ) (r : X ⟶ Sℂ)
    [LocallyOfFiniteType s] [LocallyOfFiniteType r] (hs : p ≫ r = s)
    {δ : Type*} [Finite δ] (z : δ → M) (D : δ → M.Opens) (n : ℕ)
    (hd : Order.krullDim X = ↑(n + 2 : ℕ))
    (hz : ∀ i, Order.coheight (z i) = 1 ∧ (D i : Set M) = (closure {z i})ᶜ)
    (hD : ∀ y : {g : Sℂ ⟶ M // g ≫ s = 𝟙 _},
      let x := y.val (IsLocalRing.closedPoint ℂ)
      (∀ i, x ∈ D i) ↔ ∃ O : X.Opens, p x ∈ O ∧ IsIso (p ∣_ O))
    (hr : ∀ x : M, IsClosed {x} → IsRegularLocalRing (M.presheaf.stalk x))
    (ha : ∀ x : M, IsClosed {x} →
      let R := M.presheaf.stalk x
      ∃ a : {i // z i ⤳ x} → IsLocalRing.maximalIdeal R,
        LinearIndependent (IsLocalRing.ResidueField R)
          (fun i => (IsLocalRing.maximalIdeal R).toCotangent (a i)) ∧
        ∀ i, ∀ hi : z i ⤳ x, Ideal.comap (M.presheaf.stalkSpecializes hi).hom
          (IsLocalRing.maximalIdeal (M.presheaf.stalk (z i))) = Ideal.span {(a ⟨i, hi⟩ : R)}) :
    (∀ x : M, (∀ i, x ∈ D i) ↔ ∃ O : X.Opens, p x ∈ O ∧ IsIso (p ∣_ O)) ∧
      nativeDiscPointDivisorParameters s z (n + 2) := by
  have h := resolution_open_of_points s p D hD
  have hg (i : δ) : genericPoint M ∈ D i := by
    change genericPoint M ∈ (D i : Set M)
    rw [(hz i).2, Set.mem_compl_iff, ← specializes_iff_mem_closure]
    intro hi
    have hmax : IsMax (z i) := fun y _ =>
      Scheme.le_iff_specializes.mpr (hi.trans (genericPoint_specializes y))
    exact one_ne_zero ((hz i).1.symm.trans (Order.coheight_eq_zero.mpr hmax))
  obtain ⟨O, hO, hi⟩ := (h _).mp hg
  refine ⟨h, divisor_parameters_of_cotangent s z n ?_⟩
  intro x hx
  exact ⟨resolution_cotangent_rank p s r hs O ⟨⟨_, hO⟩⟩ hi (n + 2) hd x hx (hr x hx),
    ha x hx⟩

end MMPCheck.Projective
end
