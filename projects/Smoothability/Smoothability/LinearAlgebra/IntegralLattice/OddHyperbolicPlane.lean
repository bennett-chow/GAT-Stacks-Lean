/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.IntegralLattice.EvenSublattice
public import Smoothability.LinearAlgebra.IntegralLattice.HyperbolicDiscriminant
import Mathlib.Tactic.FinCases

/-!
# The intrinsic even core of the odd split plane

The odd split plane has Gram matrix `diag(1,-1)` on the standard integral
carrier in `ℚ²`. Its intrinsic even sublattice is isometric to `2H` by
`(m,n) ↦ (m+n,m-n)`. The same description holds after adding any even
orthogonal summand.
-/

public section

namespace TauCeti.IntegralLattice

/-- The odd unimodular split plane with Gram matrix `diag(1,-1)`. -/
noncomputable def oddHyperbolicPlane : IntegralLattice (Fin 2 → ℚ) := by
  let _ : DecidableEq (Fin 2) := Classical.decEq _
  exact ofGramMatrix (Pi.basisFun ℚ (Fin 2)) !![1, 0; 0, -1] (by decide)

@[simp]
theorem mem_oddHyperbolicPlane_carrier_iff (x : Fin 2 → ℚ) :
    x ∈ oddHyperbolicPlane.carrier ↔ ∀ i, ∃ n : ℤ, (n : ℚ) = x i := by
  classical
  rw [oddHyperbolicPlane, ofGramMatrix_carrier, Module.Basis.mem_span_iff_repr_mem]
  simp [Pi.basisFun_repr]

@[simp]
theorem oddHyperbolicPlane_form_apply (x y : Fin 2 → ℚ) :
    oddHyperbolicPlane.form x y = x 0 * y 0 - x 1 * y 1 := by
  let _ : DecidableEq (Fin 2) := Classical.decEq _
  rw [oddHyperbolicPlane, ofGramMatrix_form, Matrix.toBilin_apply]
  simp [Fin.sum_univ_two, sub_eq_add_neg]

/-- The determinant of the odd split plane is minus one. -/
@[simp]
theorem oddHyperbolicPlane_determinant : oddHyperbolicPlane.determinant = -1 := by
  rw [oddHyperbolicPlane, determinant_ofGramMatrix]
  norm_num [Matrix.det_fin_two]

instance : oddHyperbolicPlane.IsNondegenerate :=
  ⟨oddHyperbolicPlane.determinant_ne_zero_iff.mp (by simp)⟩

/-- The odd split plane is unimodular. -/
theorem isUnimodular_oddHyperbolicPlane : oddHyperbolicPlane.IsUnimodular := by
  rw [isUnimodular_iff_isUnit_determinant, oddHyperbolicPlane_determinant]
  exact isUnit_neg_one

/-- The standard split plane is odd: its first basis vector has norm one. -/
theorem not_isEven_oddHyperbolicPlane : ¬ oddHyperbolicPlane.IsEven := by
  intro h
  have hx : (![1, 0] : Fin 2 → ℚ) ∈ oddHyperbolicPlane.carrier := by
    rw [mem_oddHyperbolicPlane_carrier_iff, Fin.forall_fin_two]
    exact ⟨⟨1, by norm_num⟩, ⟨0, by norm_num⟩⟩
  obtain ⟨n, hn⟩ := (oddHyperbolicPlane.isEven_iff_forall_norm.mp h) ⟨![1, 0], hx⟩
  norm_num [norm_apply, oddHyperbolicPlane_form_apply] at hn
  have hi : (1 : ℤ) = 2 * n := by exact_mod_cast hn
  omega

/-- The intrinsic even core has index two in the odd split plane. -/
theorem natCard_quotient_evenSubmodule_oddHyperbolicPlane :
    Nat.card (oddHyperbolicPlane ⧸ oddHyperbolicPlane.evenSubmodule) = 2 :=
  oddHyperbolicPlane.natCard_quotient_evenSubmodule not_isEven_oddHyperbolicPlane

/-- An integral vector in the odd split plane belongs to the intrinsic even
core precisely when its two coordinates have the same parity. -/
theorem intVector_mem_oddHyperbolic_evenSublattice_iff (a b : ℤ) :
    ![(a : ℚ), (b : ℚ)] ∈ oddHyperbolicPlane.evenSublattice.carrier ↔ Even (a - b) := by
  rw [mem_evenSublattice_carrier_iff_norm]
  constructor
  · rintro ⟨_, n, hn⟩
    simp only [oddHyperbolicPlane_form_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hn
    have hi : a * a - b * b = 2 * n := by exact_mod_cast hn
    have he : Even (a * a - b * b) := even_iff_two_dvd.mpr ⟨n, hi⟩
    simpa only [Int.even_sub, Int.even_mul, or_self] using he
  · intro h
    have he : Even (a * a - b * b) := by
      simpa only [Int.even_sub, Int.even_mul, or_self] using h
    obtain ⟨n, hn⟩ := even_iff_two_dvd.mp he
    constructor
    · rw [mem_oddHyperbolicPlane_carrier_iff, Fin.forall_fin_two]
      exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    · refine ⟨n, ?_⟩
      simp only [oddHyperbolicPlane_form_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact_mod_cast hn

/-- The rational coordinates adapted to the even core. -/
def oddHyperbolicEvenCoordinates : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) where
  toFun x := ![x 0 + x 1, x 0 - x 1]
  invFun y := ![(y 0 + y 1) / 2, (y 0 - y 1) / 2]
  left_inv x := by ext i; fin_cases i <;> dsimp <;> ring
  right_inv y := by ext i; fin_cases i <;> dsimp <;> ring
  map_add' x y := by ext i; fin_cases i <;> dsimp <;> ring
  map_smul' a x := by ext i; fin_cases i <;> dsimp <;> ring

@[simp]
theorem oddHyperbolicEvenCoordinates_apply (x : Fin 2 → ℚ) :
    oddHyperbolicEvenCoordinates x = ![x 0 + x 1, x 0 - x 1] := by rfl

@[simp]
theorem oddHyperbolicEvenCoordinates_symm_apply (x : Fin 2 → ℚ) :
    oddHyperbolicEvenCoordinates.symm x = ![(x 0 + x 1) / 2, (x 0 - x 1) / 2] := by rfl

/-- The actual intrinsic even sublattice of the odd split plane is `2H`. -/
noncomputable def oddHyperbolicEvenSublatticeIsometry :
    Isometry doubledHyperbolicPlane oddHyperbolicPlane.evenSublattice where
  toIsometryEquiv :=
    { toLinearEquiv := oddHyperbolicEvenCoordinates
      map_app' x y := by
        rw [evenSublattice_form, oddHyperbolicPlane_form_apply, smul_form,
          LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, hyperbolicPlane_form_apply]
        norm_num
        ring }
  map_carrier := by
    ext y
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' := (mem_hyperbolicPlane_carrier_iff x).mp hx
      obtain ⟨a, ha⟩ := hx' 0
      obtain ⟨b, hb⟩ := hx' 1
      change oddHyperbolicEvenCoordinates x ∈ oddHyperbolicPlane.evenSublattice.carrier
      rw [oddHyperbolicEvenCoordinates_apply, ← ha, ← hb, ← Int.cast_add, ← Int.cast_sub,
        intVector_mem_oddHyperbolic_evenSublattice_iff]
      exact ⟨b, by ring⟩
    · intro hy
      have hy' := (mem_oddHyperbolicPlane_carrier_iff y).mp
        (oddHyperbolicPlane.evenSublattice_carrier_le hy)
      obtain ⟨a, ha⟩ := hy' 0
      obtain ⟨b, hb⟩ := hy' 1
      have hyrep : y = ![(a : ℚ), (b : ℚ)] := by
        ext i
        fin_cases i
        · exact ha.symm
        · exact hb.symm
      rw [hyrep] at hy ⊢
      obtain ⟨k, hk⟩ := (intVector_mem_oddHyperbolic_evenSublattice_iff a b).mp hy
      refine ⟨![((b + k : ℤ) : ℚ), (k : ℚ)], ?_, ?_⟩
      · rw [smul_carrier, mem_hyperbolicPlane_carrier_iff, Fin.forall_fin_two]
        exact ⟨⟨b + k, rfl⟩, ⟨k, rfl⟩⟩
      · change oddHyperbolicEvenCoordinates _ = _
        rw [oddHyperbolicEvenCoordinates_apply]
        ext i
        fin_cases i <;> dsimp
        · exact_mod_cast (show b + k + k = a by omega)
        · push_cast
          ring

@[simp]
theorem oddHyperbolicEvenSublatticeIsometry_apply (x : Fin 2 → ℚ) :
    oddHyperbolicEvenSublatticeIsometry x = ![x 0 + x 1, x 0 - x 1] := by
  exact oddHyperbolicEvenCoordinates_apply x

/-- The odd split plane has one positive and one negative direction. -/
theorem oddHyperbolicPlane_signature : oddHyperbolicPlane.signature = (1, 0, 1) := by
  have h := oddHyperbolicEvenSublatticeIsometry.signature_eq
  rw [evenSublattice_signature, signature_smul_of_pos (by norm_num : (0 : ℤ) < 2)] at h
  exact h.symm.trans hyperbolicPlane_signature

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The intrinsic even core of `C ⊥ ⟨1,-1⟩` is `C ⊥ 2H` whenever `C` is even. -/
noncomputable def stabilizedEvenSublatticeIsometry (C : IntegralLattice V) (hC : C.IsEven) :
    Isometry (C.orthogonalSum doubledHyperbolicPlane)
      (C.orthogonalSum oddHyperbolicPlane).evenSublattice :=
  ((Isometry.refl C).orthogonalSum oddHyperbolicEvenSublatticeIsometry).trans
    (Isometry.ofEq (evenSublattice_orthogonalSum_of_isEven C oddHyperbolicPlane hC).symm)

end TauCeti.IntegralLattice
