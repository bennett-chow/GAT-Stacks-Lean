/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted isolated check for the Chow–Lu exceptional-fiber proof.
-/
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-! # Clearing a single denominator for the primitive coordinate

Let A be a finite domain over the domain R, with fraction fields F and K.
If b generates F over K, then a single nonzero r in R satisfies rA ⊆ R[b].
The chosen r works simultaneously for all specializations away from its zeros.
-/

open Polynomial IntermediateField
open scoped nonZeroDivisors

namespace MMPCheck

variable {R A : Type*} [CommRing R] [IsDomain R] [CommRing A]
    [Algebra R A] (K F : Type*) [Field K] [Field F]
    [Algebra R K] [IsFractionRing R K] [Algebra A F] [IsFractionRing A F]
    [Algebra R F] [Algebra K F] [IsScalarTower R A F] [IsScalarTower R K F]

/-- The same finite spanning set works after passing to both fraction fields. -/
theorem finite_generic_field [IsDomain A] [Module.Finite R A] :
    FiniteDimensional K F := by
  have hinj : Function.Injective (algebraMap R F) := by
    rw [IsScalarTower.algebraMap_eq R K F]
    exact (algebraMap K F).injective.comp (IsFractionRing.injective R K)
  obtain ⟨v, hv, e⟩ := Submodule.fg_def.mp (Module.Finite.fg_top (R := R) (M := A))
  have hsub : (Ideal.span ({1} : Set A) : Set A) ⊆ Submodule.span R v := by
    rw [e]
    exact fun _ _ => trivial
  have h := IsFractionRing.ideal_span_singleton_map_subset R (K := K) hinj hsub
  rw [map_one, Ideal.span_singleton_one] at h
  have he : Submodule.span K (algebraMap A F '' v) = ⊤ :=
    top_unique fun x _ => h (show x ∈ (⊤ : Ideal F) from trivial)
  apply Module.Finite.of_fg_top
  rw [← he]
  exact Submodule.fg_span (hv.image (algebraMap A F))

/-- First clear the denominators of a polynomial expression for one element. -/
private theorem clear_one_coordinate [Algebra.IsAlgebraic K F] (b x : A)
    (gen : K⟮algebraMap A F b⟯ = ⊤) :
    ∃ r : R, r ≠ 0 ∧ r • x ∈ Algebra.adjoin R ({b} : Set A) := by
  have h : algebraMap A F x ∈ Algebra.adjoin K ({algebraMap A F b} : Set F) := by
    rw [Algebra.adjoin_eq_top_of_primitive_element (Algebra.IsAlgebraic.isAlgebraic _) gen]
    trivial
  obtain ⟨p, hp⟩ := Algebra.adjoin_mem_exists_aeval K _ h
  obtain ⟨r, hr, he⟩ := IsLocalization.integerNormalization_spec R⁰ p
  refine ⟨r, nonZeroDivisors.ne_zero hr, ?_⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨IsLocalization.integerNormalization R⁰ p, ?_⟩
  apply IsFractionRing.injective A F
  change algebraMap A F (aeval b (IsLocalization.integerNormalization R⁰ p)) = _
  rw [← aeval_algebraMap_apply, ← aeval_map_algebraMap K, he,
    AlgHom.map_smul_of_tower, hp]
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]

/-- A uniform denominator comes from a finite set of R-module generators.
No freeness or pointwise bound on the number of generators is needed. -/
theorem primitive_conductor [Module.Finite R A] [Algebra.IsAlgebraic K F] (b : A)
    (gen : K⟮algebraMap A F b⟯ = ⊤) :
    ∃ r : R, r ≠ 0 ∧ ∀ x : A, ∃ p : R[X], aeval b p = algebraMap R A r * x := by
  classical
  obtain ⟨n, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (Module.Finite.fg_top (R := R) (M := A))
  choose c hc hx using fun i => clear_one_coordinate (R := R) K F b (v i) gen
  let r := ∏ i, c i
  refine ⟨r, Finset.prod_ne_zero_iff.mpr (fun i _ => hc i), ?_⟩
  intro x
  let B := Algebra.adjoin R ({b} : Set A)
  have mem : x ∈ Submodule.span R (Set.range v) := by rw [hv]; trivial
  rw [← Algebra.smul_def]
  apply Algebra.adjoin_mem_exists_aeval
  change r • x ∈ B
  induction mem using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem c (Finset.mem_univ i)
    rw [show r = c i * t from ht, mul_comm, mul_smul]
    exact B.smul_mem (hx i) t
  | zero => rw [smul_zero]; exact B.zero_mem
  | add x y _ _ hx hy => rw [smul_add]; exact B.add_mem hx hy
  | smul s x _ hx => rw [smul_comm]; exact B.smul_mem hx s

end MMPCheck
