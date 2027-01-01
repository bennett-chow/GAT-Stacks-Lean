/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ComplexSpecialLinearCoordinates
public import Smoothability.Topology.Puncturing
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.AlgebraicTopology.FundamentalGroup.Product

/-! # The actual complex special linear group in rank two is simply connected

Its ordinary matrix topology is homeomorphic to the product of the punctured complex plane
pair and one complex coordinate. Simple connectivity follows from the proved puncturing theorem
in real dimension four; this is a theorem about the original group, not a replacement carrier.
-/

public section
noncomputable section

open Set Complex
open scoped MatrixGroups ComplexConjugate

namespace Smoothability

/-- The denominator is a continuous polynomial in the coordinates and their conjugates. -/
theorem continuous_complexPairDenominator : Continuous complexPairDenominator := by
  unfold complexPairDenominator
  fun_prop

/-- Reconstruction is continuous into the actual matrix-group topology. -/
theorem continuous_complexSpecialLinearFromCoordinates :
    Continuous complexSpecialLinearFromCoordinates := by
  have hi : Continuous fun p : NonzeroComplexPair × ℂ =>
      (complexPairDenominator p.1.val)⁻¹ :=
    (continuous_complexPairDenominator.comp continuous_fst.subtype_val).inv₀
      (fun p => complexPairDenominator_ne_zero p.1)
  change Continuous (fun p : NonzeroComplexPair × ℂ =>
    (⟨!![p.1.val.1, -conj p.1.val.2 / complexPairDenominator p.1.val + p.2 * p.1.val.1;
      p.1.val.2, conj p.1.val.1 / complexPairDenominator p.1.val + p.2 * p.1.val.2], _⟩ :
      {A : Matrix (Fin 2) (Fin 2) ℂ // A.det = 1}))
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, div_eq_mul_inv] <;> fun_prop

/-- The actual first-column and shear coordinates vary continuously on the matrix group. -/
theorem continuous_complexSpecialLinearCoordinates :
    Continuous complexSpecialLinearCoordinates := by
  have he (i j : Fin 2) : Continuous fun A : SL(2, ℂ) => A i j := by fun_prop
  have hc : Continuous fun A : SL(2, ℂ) => (A 0 0, A 1 0) := (he 0 0).prodMk (he 1 0)
  have hd : Continuous fun A : SL(2, ℂ) => complexPairDenominator (A 0 0, A 1 0) :=
    continuous_complexPairDenominator.comp hc
  exact (hc.subtype_mk _).prodMk
    ((((Complex.continuous_conj.comp (he 0 0)).mul (he 0 1)).add
      ((Complex.continuous_conj.comp (he 1 0)).mul (he 1 1))).div hd
      (fun A => complexPairDenominator_ne_zero (complexSpecialLinearCoordinates A).1))

/-- Global coordinates on the original determinant-one matrix group. -/
@[expose] def complexSpecialLinearHomeomorph : SL(2, ℂ) ≃ₜ NonzeroComplexPair × ℂ where
  toFun := complexSpecialLinearCoordinates
  invFun := complexSpecialLinearFromCoordinates
  left_inv := complexSpecialLinearFromCoordinates_coordinates
  right_inv := complexSpecialLinearCoordinates_fromCoordinates
  continuous_toFun := continuous_complexSpecialLinearCoordinates
  continuous_invFun := continuous_complexSpecialLinearFromCoordinates

/-- The actual nonzero-vector coordinate space is simply connected in real dimension four. -/
theorem nonzeroComplexPair_simplyConnectedSpace : SimplyConnectedSpace NonzeroComplexPair := by
  change SimplyConnectedSpace ↥(({(0 : ℂ × ℂ)} : Set (ℂ × ℂ))ᶜ)
  exact isSimplyConnected_compl_finite (E := ℂ × ℂ) (X := ℂ × ℂ)
    (by norm_num [← Module.finrank_eq_rank, Module.finrank_prod]) (finite_singleton 0)

/-- The original rank-two complex special linear group is simply connected. -/
theorem complexSpecialLinear_simplyConnectedSpace : SimplyConnectedSpace SL(2, ℂ) := by
  let := nonzeroComplexPair_simplyConnectedSpace
  exact complexSpecialLinearHomeomorph.toHomotopyEquiv.simplyConnectedSpace

/-- The punctured first-column space is locally path connected in its original topology. -/
theorem nonzeroComplexPair_locallyPathConnectedSpace :
    LocallyPathConnectedSpace NonzeroComplexPair := by
  change LocallyPathConnectedSpace ↥(({(0 : ℂ × ℂ)} : Set (ℂ × ℂ))ᶜ)
  exact isOpen_compl_singleton.locallyPathConnectedSpace

/-- Local path connectedness also transports to the original special linear group. -/
theorem complexSpecialLinear_locallyPathConnectedSpace : LocallyPathConnectedSpace SL(2, ℂ) := by
  let := nonzeroComplexPair_locallyPathConnectedSpace
  exact complexSpecialLinearHomeomorph.symm.locallyPathConnectedSpace

end Smoothability
