/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted isolated check for the Chow–Lu exceptional-fiber proof.
-/
import GenericConductor
import SpecializedRoot
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # The generic embeddings and a common good specialization set

Construct the generic embeddings before choosing the primitive element.
This leaves the user free to impose finitely many further separation conditions.
-/

open Polynomial IntermediateField

namespace MMPCheck

/-- Every specialization gives a root. On inverting the product of the
conductor denominator with the resultant, all the roots are simple and
each determines exactly one homomorphism on the original algebra. -/
theorem generic_root_data {k R A : Type} [Field k] [CharZero k] [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Algebra k R] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (g : R →ₐ[k] A) (hinj : Function.Injective g)
    (hint : g.toRingHom.IsIntegral) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ι : Type) (_ : Finite ι)
      (u : ι → A →ₐ[k] L), Function.Injective u ∧
    ∀ b : A, Function.Injective (fun i => u i b) →
    ∃ (q : R[X]) (D : R), q.Monic ∧ 0 < q.natDegree ∧ Irreducible q ∧ D ≠ 0 ∧
      (∀ ψ : R →ₐ[k] k, ψ D ≠ 0 → (q.map ψ.toRingHom).Separable) ∧
      (∀ α : A →ₐ[k] k, (q.map (α.comp g).toRingHom).IsRoot (α b)) ∧
      ∀ ψ : R →ₐ[k] k, ψ D ≠ 0 → ∀ z, (q.map ψ.toRingHom).IsRoot z →
        ∃! α : A →ₐ[k] k, α.comp g = ψ ∧ α b = z := by
  let : Algebra R A := g.toRingHom.toAlgebra
  have : IsScalarTower k R A := IsScalarTower.of_algHom g
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hinj
  have : Module.IsTorsionFree R A := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have : Algebra.FiniteType R A := Algebra.FiniteType.of_restrictScalars_finiteType k R A
  have : Algebra.IsIntegral R A := ⟨hint⟩
  have : Module.Finite R A := Algebra.IsIntegral.finite
  let K := FractionRing R
  let F := FractionRing A
  let L := AlgebraicClosure K
  let : Algebra K F := FractionRing.liftAlgebra R F
  have : IsScalarTower R K F := FractionRing.isScalarTower_liftAlgebra R F
  have : IsScalarTower k K F := IsScalarTower.to₁₃₄ k R K F
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap k R).injective
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  have : FiniteDimensional K F := finite_generic_field (R := R) (A := A) K F
  let u : (F →ₐ[K] L) → A →ₐ[k] L := fun σ =>
    (σ.restrictScalars k).comp (IsScalarTower.toAlgHom k A F)
  have hu : Function.Injective u := by
    intro σ τ e
    apply AlgHom.toRingHom_injective
    apply IsFractionRing.ringHom_ext (A := A)
    intro a
    exact AlgHom.congr_fun e a
  refine ⟨L, inferInstance, inferInstance, F →ₐ[K] L, inferInstance, u, hu, ?_⟩
  intro b hb
  have gen : K⟮algebraMap A F b⟯ = ⊤ :=
    (Field.primitive_element_iff_algHom_eq_of_eval' K L
      (fun _ => IsAlgClosed.splits _) (algebraMap A F b)).mpr hb
  obtain ⟨r, hr, hs⟩ := primitive_conductor (R := R) K F b gen
  have hi : IsIntegral R b := hint b
  let q := minpoly R b
  have hm : q.Monic := minpoly.monic hi
  have hir : Irreducible q := minpoly.irreducible hi
  have hgen : Irreducible (q.map (algebraMap R K)) :=
    hm.irreducible_iff_irreducible_map_fraction_map.mp hir
  let Δ := resultant q q.derivative
  obtain ⟨hΔ, hsimple⟩ := simple_specialization (algebraMap R K) q hm hgen.separable
  refine ⟨q, r * Δ, hm, minpoly.natDegree_pos hi, hir, mul_ne_zero hr hΔ, ?_, ?_, ?_⟩
  · intro ψ hψ
    rw [_root_.map_mul] at hψ
    exact hsimple ψ.toRingHom (right_ne_zero_of_mul hψ)
  · intro α
    have h := hom_eval₂ q g.toRingHom α.toRingHom b
    have hz : q.eval₂ g.toRingHom b = 0 := minpoly.aeval R b
    rw [hz, map_zero] at h
    rw [IsRoot.def, eval_map]
    exact h.symm
  · intro ψ hψ z hz
    rw [_root_.map_mul] at hψ
    obtain ⟨α, ⟨ha, he⟩, huniq⟩ :=
      lift_specialized_root b hi r hs ψ (left_ne_zero_of_mul hψ) z hz
    refine ⟨α, ⟨AlgHom.ext ha, he⟩, ?_⟩
    rintro β ⟨hβ, hzβ⟩
    exact huniq β ⟨fun t => AlgHom.congr_fun hβ t, hzβ⟩

end MMPCheck
