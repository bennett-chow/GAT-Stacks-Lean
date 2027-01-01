import IndexTheory.Donaldson.IntegralForm
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Characteristic vectors form an actual integral coset

The diagonal of a symmetric integral bilinear form is additive modulo two.
The proofs in this file use the existing intrinsic `IsCharacteristic` predicate
and actual linear maps on the lattice. They do not assert topological spin-c
realization or any analytic conclusion of Elkies's theorem.
-/

namespace IndexTheory.Donaldson

noncomputable section
open Module

variable {V : Type*} [AddCommGroup V] [Module ℤ V]

private def quadraticParityAdd (B : LinearMap.BilinForm ℤ V) (hS : B.IsSymm) :
    V →+ ZMod 2 where
  toFun x := (B x x : ZMod 2)
  map_zero' := by simp
  map_add' x y := by
    simp only [map_add, LinearMap.add_apply, Int.cast_add]
    rw [hS.eq y x]
    have htwo : (B x y : ZMod 2) + (B x y : ZMod 2) = 0 := by
      exact CharTwo.add_self_eq_zero _
    linear_combination htwo

/-- The quadratic diagonal becomes an actual linear functional modulo two. -/
def quadraticParity (B : LinearMap.BilinForm ℤ V) (hS : B.IsSymm) :
    V →ₗ[ℤ] ZMod 2 where
  toFun := quadraticParityAdd B hS
  map_add' := (quadraticParityAdd B hS).map_add
  map_smul' := by
    intro z x
    simpa only [Int.cast_id, RingHom.id_apply] using
      map_intCast_smul (quadraticParityAdd B hS) ℤ ℤ z x

@[simp] theorem quadraticParity_apply (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (x : V) :
    quadraticParity B hS x = (B x x : ZMod 2) := rfl

private def integerParity : ℤ →ₗ[ℤ] ZMod 2 :=
  (Int.castAddHom (ZMod 2)).toIntLinearMap

private theorem isCharacteristic_iff_parity_maps (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (c : V) :
    IsCharacteristic B c ↔ integerParity.comp (B c) = quadraticParity B hS := by
  rw [LinearMap.ext_iff]
  apply forall_congr'
  intro x
  change (2 ∣ B c x - B x x) ↔ (B c x : ZMod 2) = (B x x : ZMod 2)
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num

/-- The intrinsic divisibility condition can be read as equality modulo two. -/
theorem isCharacteristic_iff_mod_two (B : LinearMap.BilinForm ℤ V) (c : V) :
    IsCharacteristic B c ↔ ∀ x, (B c x : ZMod 2) = (B x x : ZMod 2) := by
  apply forall_congr'
  intro x
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num

/-- Checking a symmetric form's characteristic condition on a basis suffices. -/
theorem isCharacteristic_iff_basis {ι : Type*} (b : Basis ι ℤ V)
    (B : LinearMap.BilinForm ℤ V) (hS : B.IsSymm) (c : V) :
    IsCharacteristic B c ↔ ∀ i, 2 ∣ B c (b i) - B (b i) (b i) := by
  constructor
  · intro hc i
    exact hc (b i)
  · intro hc
    apply (isCharacteristic_iff_parity_maps B hS c).mpr
    apply b.ext
    intro i
    change (B c (b i) : ZMod 2) = (B (b i) (b i) : ZMod 2)
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hc i

/-- A unimodular symmetric form on a free integral module has a characteristic
vector. Finite generation is unnecessary for this algebraic existence result. -/
theorem exists_characteristic [Module.Free ℤ V]
    (B : LinearMap.BilinForm ℤ V) (hS : B.IsSymm) (hU : IsUnimodular B) :
    ∃ c, IsCharacteristic B c := by
  let b := Module.Free.chooseBasis ℤ V
  let f : V →ₗ[ℤ] ℤ := b.constr ℤ (fun i => B (b i) (b i))
  obtain ⟨c, hc⟩ := hU.surjective f
  refine ⟨c, (isCharacteristic_iff_basis b B hS c).mpr ?_⟩
  intro i
  have hi : B c (b i) = B (b i) (b i) := by
    simpa only [f, Basis.constr_basis] using LinearMap.congr_fun hc (b i)
  simp [hi]

/-- Translating a characteristic vector by twice a lattice vector preserves
the characteristic condition, with no definiteness assumption. -/
theorem characteristic_add_two_smul (B : LinearMap.BilinForm ℤ V)
    {c : V} (hc : IsCharacteristic B c) (z : V) :
    IsCharacteristic B (c + (2 : ℤ) • z) := by
  intro x
  have hx := hc x
  have hz : B ((2 : ℤ) • z) x = 2 * B z x := by
    rw [show (2 : ℤ) • z = z + z by simpa using two_zsmul z,
      map_add, LinearMap.add_apply, two_mul]
  change 2 ∣ B (c + (2 : ℤ) • z) x - B x x
  rw [map_add, LinearMap.add_apply, hz]
  convert dvd_add (dvd_mul_right (2 : ℤ) (B z x)) hx using 1
  ring

/-- Two characteristic vectors of a free unimodular integral lattice differ
by twice a lattice vector. Symmetry is not needed once both vectors are given. -/
theorem characteristic_sub_mem_two [Module.Free ℤ V]
    (B : LinearMap.BilinForm ℤ V) (hU : IsUnimodular B)
    {c c₀ : V} (hc : IsCharacteristic B c) (hc₀ : IsCharacteristic B c₀) :
    ∃ z : V, c - c₀ = (2 : ℤ) • z := by
  let b := Module.Free.chooseBasis ℤ V
  have heven (i) : 2 ∣ B (c - c₀) (b i) := by
    have h := dvd_sub (hc (b i)) (hc₀ (b i))
    simpa only [map_sub, LinearMap.sub_apply, sub_sub_sub_cancel_right] using h
  let f : V →ₗ[ℤ] ℤ := b.constr ℤ (fun i => B (c - c₀) (b i) / 2)
  have hf : B (c - c₀) = (2 : ℤ) • f := by
    apply b.ext
    intro i
    simp only [LinearMap.smul_apply, f, Basis.constr_basis, smul_eq_mul]
    exact (Int.mul_ediv_cancel' (heven i)).symm
  obtain ⟨z, hz⟩ := hU.surjective f
  refine ⟨z, hU.injective ?_⟩
  ext x
  rw [show (2 : ℤ) • z = z + z by simpa using two_zsmul z,
    map_add, LinearMap.add_apply, hz]
  simpa only [LinearMap.smul_apply, smul_eq_mul, two_mul] using
      LinearMap.congr_fun hf x

/-- The complete characteristic set is one coset of twice the lattice. -/
theorem isCharacteristic_iff_add_two_smul [Module.Free ℤ V]
    (B : LinearMap.BilinForm ℤ V) (hU : IsUnimodular B)
    {c₀ : V} (hc₀ : IsCharacteristic B c₀) (c : V) :
    IsCharacteristic B c ↔ ∃ z : V, c = c₀ + (2 : ℤ) • z := by
  constructor
  · intro hc
    obtain ⟨z, hz⟩ := characteristic_sub_mem_two B hU hc hc₀
    exact ⟨z, by rw [← hz]; abel⟩
  · rintro ⟨z, rfl⟩
    exact characteristic_add_two_smul B hc₀ z

/-- A symmetric unimodular form on a free integral module has exactly one
characteristic coset modulo twice the lattice. This is an algebraic result;
identifying this coset with determinant classes requires spin-c topology. -/
theorem exists_characteristic_coset [Module.Free ℤ V]
    (B : LinearMap.BilinForm ℤ V) (hS : B.IsSymm) (hU : IsUnimodular B) :
    ∃ c₀ : V, IsCharacteristic B c₀ ∧
      ∀ c : V, IsCharacteristic B c ↔ ∃ z : V, c = c₀ + (2 : ℤ) • z := by
  obtain ⟨c₀, hc₀⟩ := exists_characteristic B hS hU
  exact ⟨c₀, hc₀, isCharacteristic_iff_add_two_smul B hU hc₀⟩

/-- Characteristic squares are constant modulo eight on their actual integral
coset. This does not identify that residue with the signature. -/
theorem characteristic_norm_sub_dvd_eight [Module.Free ℤ V]
    (B : LinearMap.BilinForm ℤ V) (hS : B.IsSymm) (hU : IsUnimodular B)
    {c c₀ : V} (hc : IsCharacteristic B c) (hc₀ : IsCharacteristic B c₀) :
    8 ∣ B c c - B c₀ c₀ := by
  obtain ⟨z, rfl⟩ := (isCharacteristic_iff_add_two_smul B hU hc₀ c).mp hc
  obtain ⟨a, ha⟩ := hc₀ z
  refine ⟨a + B z z, ?_⟩
  rw [show (2 : ℤ) • z = z + z by simpa using two_zsmul z]
  simp only [map_add, LinearMap.add_apply, hS.eq z c₀]
  linarith

end
end IndexTheory.Donaldson
