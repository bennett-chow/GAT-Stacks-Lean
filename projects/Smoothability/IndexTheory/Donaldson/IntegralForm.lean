/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors

Adapted from the source recorded in source-provenance.json for the isolated
Lean 4.36 integration. The original producer file is unchanged.
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic


/-!
# Integral forms for Donaldson diagonalization

Independent algebra: no manifold invariant is defined using a gauge-theory
conclusion. `IsStandard` requires an integral linear equivalence, not merely a
real diagonalization or a basis of a finite-index sublattice.
-/

@[expose] public section
namespace IndexTheory.Donaldson

open scoped BigOperators
universe u
variable {V : Type u} [AddCommGroup V] [Module ℤ V]

/-- Intrinsic characteristic-vector condition. -/
def IsCharacteristic (B : LinearMap.BilinForm ℤ V) (c : V) : Prop :=
  ∀ x : V, 2 ∣ B c x - B x x

/-- Positivity on nonzero lattice vectors; rank zero is included. -/
def PositiveDefinite (B : LinearMap.BilinForm ℤ V) : Prop :=
  ∀ x : V, x ≠ 0 → 0 < B x x

/-- Perfectness over the integers, not just nondegeneracy over a field. -/
def IsUnimodular (B : LinearMap.BilinForm ℤ V) : Prop :=
  Function.Bijective (B : V → (V →ₗ[ℤ] ℤ))

/-- Standard integral dot product. -/
def standardForm (n : ℕ) : LinearMap.BilinForm ℤ (Fin n → ℤ) where
  toFun x :=
    { toFun := fun y => ∑ i, x i * y i
      map_add' := by intros; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum, mul_left_comm] }
  map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by intros; ext; simp [Finset.mul_sum, mul_assoc]

/-- Isometry with a finite rank standard integral lattice. The rank is a conclusion. -/
def IsStandard (B : LinearMap.BilinForm ℤ V) : Prop :=
  ∃ n : ℕ, ∃ e : V ≃ₗ[ℤ] (Fin n → ℤ),
    ∀ x y : V, B x y = standardForm n (e x) (e y)

/-- Both choices of orientation, without any mixed-sign conclusion. -/
def IsSignedStandard (B : LinearMap.BilinForm ℤ V) : Prop :=
  IsStandard B ∨ IsStandard (-B)

/-- A definite form has one common sign, not an arbitrary diagonal signature. -/
def IsDefinite (B : LinearMap.BilinForm ℤ V) : Prop :=
  PositiveDefinite B ∨ PositiveDefinite (-B)

@[simp] theorem standardForm_apply (n : ℕ) (x y : Fin n → ℤ) :
    standardForm n x y = ∑ i, x i * y i := rfl

@[simp] theorem isCharacteristic_neg_iff (B : LinearMap.BilinForm ℤ V) (c : V) :
    IsCharacteristic (-B) c ↔ IsCharacteristic B c := by
  unfold IsCharacteristic
  apply forall_congr'
  intro x
  change (2 ∣ -B c x - -B x x) ↔ (2 ∣ B c x - B x x)
  rw [show -B c x - -B x x = -(B c x - B x x) by ring]
  exact dvd_neg

@[simp] theorem isSignedStandard_neg_iff (B : LinearMap.BilinForm ℤ V) :
    IsSignedStandard (-B) ↔ IsSignedStandard B := by
  simp only [IsSignedStandard, neg_neg, or_comm]

@[simp] theorem isDefinite_neg_iff (B : LinearMap.BilinForm ℤ V) :
    IsDefinite (-B) ↔ IsDefinite B := by
  simp only [IsDefinite, neg_neg, or_comm]

theorem standardForm_isStandard (n : ℕ) : IsStandard (standardForm n) :=
  ⟨n, LinearEquiv.refl ℤ _, fun _ _ => rfl⟩

theorem standardForm_positiveDefinite (n : ℕ) : PositiveDefinite (standardForm n) := by
  intro x hx
  have hex : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := hex
  change 0 < ∑ i, x i * x i
  apply Finset.sum_pos'
  · intro j _
    exact mul_self_nonneg (x j)
  · exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- In a standard basis, characteristic coordinates are odd. -/
theorem characteristic_standard_coordinate (n : ℕ) (c : Fin n → ℤ)
    (hc : IsCharacteristic (standardForm n) c) (i : Fin n) :
    2 ∣ c i - 1 := by
  simpa [standardForm, Pi.single_apply] using hc (Pi.single i 1)

/-- Necessary characteristic-vector inequality on the standard lattice. -/
theorem standard_characteristic_norm_ge_rank (n : ℕ) (c : Fin n → ℤ)
    (hc : IsCharacteristic (standardForm n) c) :
    (n : ℤ) ≤ standardForm n c c := by
  have hterm (i : Fin n) : (1 : ℤ) ≤ c i * c i := by
    have hd := characteristic_standard_coordinate n c hc i
    have hn : c i ≠ 0 := by
      intro hz
      norm_num [hz] at hd
    have hp := mul_self_pos.mpr hn
    omega
  simpa using Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hterm i)

/-- Splitting off a norm-one vector uses integral coefficients. -/
def orthogonalRemainder (B : LinearMap.BilinForm ℤ V) (u x : V) : V :=
  x - B u x • u

theorem orthogonalRemainder_orthogonal (B : LinearMap.BilinForm ℤ V) (u x : V)
    (hu : B u u = 1) : B u (orthogonalRemainder B u x) = 0 := by
  simp [orthogonalRemainder, hu]

theorem unit_decomposition (B : LinearMap.BilinForm ℤ V) (u x : V) :
    B u x • u + orthogonalRemainder B u x = x := by
  simp [orthogonalRemainder]

/-- The integral orthogonal splitting also splits the quadratic value. -/
theorem unit_norm_decomposition (B : LinearMap.BilinForm ℤ V)
    (hB : B.IsSymm) (u x : V) (hu : B u u = 1) :
    B x x = (B u x) ^ 2 + B (orthogonalRemainder B u x)
      (orthogonalRemainder B u x) := by
  have hxu : B x u = B u x := hB.eq x u
  simp [orthogonalRemainder, hu, hxu]
  ring

/-- Complete coordinate characterization in a standard orthonormal integral basis. -/
theorem characteristic_standard_iff (n : ℕ) (c : Fin n → ℤ) :
    IsCharacteristic (standardForm n) c ↔ ∀ i, 2 ∣ c i - 1 := by
  constructor
  · exact fun h i => characteristic_standard_coordinate n c h i
  · intro h x
    change 2 ∣ (∑ i, c i * x i) - ∑ i, x i * x i
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    have h₁ : 2 ∣ (c i - 1) * x i := dvd_mul_of_dvd_left (h i) _
    have h₂ : 2 ∣ x i * (x i - 1) := even_iff_two_dvd.mp (Int.even_mul_pred_self (x i))
    convert dvd_sub h₁ h₂ using 1
    ring

/-- The sharpness vector in the standard lattice. -/
theorem standard_ones_characteristic (n : ℕ) :
    IsCharacteristic (standardForm n) (fun _ => 1) := by
  rw [characteristic_standard_iff]
  intro i
  norm_num

theorem standard_ones_norm (n : ℕ) :
    standardForm n (fun _ => 1) (fun _ => 1) = (n : ℤ) := by
  simp

/-- Characteristic vectors are invariant under an actual integral isometry. -/
theorem characteristic_iff_of_isometry
    {W : Type*} [AddCommGroup W] [Module ℤ W]
    (B : LinearMap.BilinForm ℤ V) (C : LinearMap.BilinForm ℤ W)
    (e : V ≃ₗ[ℤ] W) (he : ∀ x y, B x y = C (e x) (e y)) (c : V) :
    IsCharacteristic B c ↔ IsCharacteristic C (e c) := by
  constructor
  · intro h y
    obtain ⟨x, rfl⟩ := e.surjective y
    simpa only [← he] using h x
  · intro h x
    simpa only [he] using h (e x)

/-- Standardness transports through integral isometries. -/
theorem standard_of_isometry
    {W : Type*} [AddCommGroup W] [Module ℤ W]
    (B : LinearMap.BilinForm ℤ V) (C : LinearMap.BilinForm ℤ W)
    (e : V ≃ₗ[ℤ] W) (he : ∀ x y, B x y = C (e x) (e y))
    (hC : IsStandard C) : IsStandard B := by
  obtain ⟨n, f, hf⟩ := hC
  exact ⟨n, e.trans f, fun x y => (he x y).trans (hf (e x) (e y))⟩

/-- The rank in the existential standardness predicate is forced by the
integral equivalence; it cannot be an arbitrary unrelated natural number. -/
theorem isStandard_with_finrank (B : LinearMap.BilinForm ℤ V) (h : IsStandard B) :
    ∃ e : V ≃ₗ[ℤ] (Fin (Module.finrank ℤ V) → ℤ),
      ∀ x y, B x y = standardForm (Module.finrank ℤ V) (e x) (e y) := by
  obtain ⟨n, e, he⟩ := h
  have hr : Module.finrank ℤ V = n := by
    simpa [Module.finrank_pi] using e.finrank_eq
  rw [hr]
  exact ⟨e, he⟩

end IndexTheory.Donaldson
