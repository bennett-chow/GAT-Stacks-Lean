/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.RingTheory.Localization.Away.Basic
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLocalRatios

/-! # Localization of a generated affine chart -/
noncomputable section
open scoped nonZeroDivisors Topology
open Set Filter DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open DifferentialGeometry.ComplexDifferential.RankMass
namespace DifferentialGeometry.PDE.RicciFlow

variable (A : Type*) [CommRing A] {K : Type*} [Field K] [Algebra A K]
variable {ι : Type*}

/-- When one denominator clears the generators of an injective
affine chart, its localization is already the base localization. -/
def nativeDiscInversePatchContract {B : Type*} [CommRing B] [Algebra A B]
    (z : ι → B) (d : A) : Prop :=
  Function.Injective (algebraMap A B) →
    Algebra.adjoin A (Set.range z) = ⊤ →
    (∀ j, ∃ r : A, z j * algebraMap A B d = algebraMap A B r) →
    ∀ (C : Type*) [CommRing C] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
      [IsLocalization.Away (algebraMap A B d) C], IsLocalization.Away d C

private lemma clear_generators {B : Type*} [CommRing B] [Algebra A B]
    (z : ι → B) (d : A) (hz : Algebra.adjoin A (Set.range z) = ⊤)
    (hd : ∀ j, ∃ r : A, z j * algebraMap A B d = algebraMap A B r)
    (b : B) : ∃ (n : ℕ) (r : A), b * algebraMap A B d ^ n = algebraMap A B r := by
  have hb : b ∈ Algebra.adjoin A (Set.range z) := by rw [hz]; exact Algebra.mem_top
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact ⟨1, by rw [pow_one]; exact hd j⟩
  | algebraMap r => exact ⟨0, r, by rw [pow_zero, mul_one]⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, u, hu⟩ := hx
    obtain ⟨m, v, hv⟩ := hy
    refine ⟨n + m, u * d ^ m + v * d ^ n, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hu, ← hv, pow_add]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨n, u, hu⟩ := hx
    obtain ⟨m, v, hv⟩ := hy
    refine ⟨n + m, u * v, ?_⟩
    rw [map_mul, ← hu, ← hv, pow_add]
    ring

/-- Every section on the selected principal chart has a numerator
in the base ring after multiplication by a power of the same entry. -/
theorem native_disc_inverse_patch {B : Type*} [CommRing B] [Algebra A B]
    (z : ι → B) (d : A) : nativeDiscInversePatchContract A z d := by
  intro hinj hz hd C _ _ _ _ _
  refine IsLocalization.Away.mk d ?_ ?_ ?_
  · rw [IsScalarTower.algebraMap_apply A B C]
    exact IsLocalization.Away.algebraMap_isUnit _
  · intro c
    obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj (algebraMap A B d) c
    obtain ⟨n, a, ha⟩ := clear_generators A z d hz hd b
    refine ⟨m + n, a, ?_⟩
    rw [IsScalarTower.algebraMap_apply A B C, pow_add, ← mul_assoc, hb,
      ← map_pow, ← map_mul, ha, IsScalarTower.algebraMap_apply A B C]
  · intro a b he
    simp only [IsScalarTower.algebraMap_apply A B C] at he
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (algebraMap A B d) he
    exact ⟨n, hinj (by simp only [map_mul, map_pow]; exact hn)⟩

end DifferentialGeometry.PDE.RicciFlow
end
