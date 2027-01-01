/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.IntegralLattice.DiagonalSignature
public import IndexTheory.Donaldson.IntegralForm

/-! # Integral standard bases and the Donaldson producer predicates -/

public section

namespace LinearMap.BilinForm

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

/-- Negating both forms preserves an actual integral isometry. -/
def IsometryEquiv.neg {R : Type*} [CommRing R] [Module R V] [Module R W]
    {B : LinearMap.BilinForm R V} {C : LinearMap.BilinForm R W}
    (e : B.IsometryEquiv C) : (-B).IsometryEquiv (-C) where
  toLinearEquiv := e.toLinearEquiv
  map_app' x y := by
    change -C (e x) (e y) = -B x y
    exact congrArg Neg.neg (e.map_app y x)

/-- The producer's positive standard form is exactly the all-positive unit diagonal. -/
theorem integralDiagonal_one_eq_standardForm (n : ℕ) :
    integralDiagonal (fun _ : Fin n => 1) = IndexTheory.Donaldson.standardForm n := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  simp only [integralDiagonal_apply, IndexTheory.Donaldson.standardForm_apply, one_mul]

/-- The negative standard form is exactly the all-negative unit diagonal. -/
theorem integralDiagonal_neg_one_eq_neg_standardForm (n : ℕ) :
    integralDiagonal (fun _ : Fin n => -1) = -IndexTheory.Donaldson.standardForm n := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  simp only [integralDiagonal_apply, IndexTheory.Donaldson.standardForm_apply,
    LinearMap.neg_apply, neg_one_mul, Finset.sum_neg_distrib]

/-- Standardness is an actual integral isometry, with rank fixed by the input module. -/
theorem isStandard_iff_nonempty_diagonal_isometry (B : LinearMap.BilinForm ℤ V) :
    IndexTheory.Donaldson.IsStandard B ↔
      Nonempty ((integralDiagonal (fun _ : Fin (Module.finrank ℤ V) => 1)).IsometryEquiv B) := by
  rw [integralDiagonal_one_eq_standardForm]
  constructor
  · intro h
    obtain ⟨e, he⟩ := IndexTheory.Donaldson.isStandard_with_finrank B h
    refine ⟨{ toLinearEquiv := e.symm, map_app' := ?_ }⟩
    intro x y
    change B (e.symm x) (e.symm y) = _
    simpa only [e.apply_symm_apply] using he (e.symm x) (e.symm y)
  · rintro ⟨e⟩
    refine ⟨Module.finrank ℤ V, e.symm.toLinearEquiv, ?_⟩
    intro x y
    exact (e.symm.map_app y x).symm

/-- The producer's signed-standard predicate requires one common sign on an
integral basis, including the empty basis in rank zero. -/
theorem isSignedStandard_iff_nonempty_constant_unit_diagonal_isometry
    (B : LinearMap.BilinForm ℤ V) :
    IndexTheory.Donaldson.IsSignedStandard B ↔
      ∃ ε : ℤ, IsUnit ε ∧
        Nonempty ((integralDiagonal (fun _ : Fin (Module.finrank ℤ V) => ε)).IsometryEquiv B) := by
  constructor
  · rintro (h | h)
    · exact ⟨1, isUnit_one, (isStandard_iff_nonempty_diagonal_isometry B).mp h⟩
    · obtain ⟨e⟩ := (isStandard_iff_nonempty_diagonal_isometry (-B)).mp h
      refine ⟨-1, by norm_num, ?_⟩
      have hneg := e.neg
      rw [integralDiagonal_one_eq_standardForm, neg_neg,
        ← integralDiagonal_neg_one_eq_neg_standardForm] at hneg
      exact ⟨hneg⟩
  · rintro ⟨ε, hε, ⟨e⟩⟩
    rcases Int.isUnit_iff.mp hε with h | h
    · subst ε
      exact Or.inl ((isStandard_iff_nonempty_diagonal_isometry B).mpr ⟨e⟩)
    · subst ε
      apply Or.inr
      apply (isStandard_iff_nonempty_diagonal_isometry (-B)).mpr
      have hneg := e.neg
      rw [integralDiagonal_neg_one_eq_neg_standardForm, neg_neg,
        ← integralDiagonal_one_eq_standardForm] at hneg
      exact ⟨hneg⟩

/-- An actual signed-standard form is, in particular, unit diagonal. -/
theorem hasUnitDiagonalization_of_isSignedStandard (B : LinearMap.BilinForm ℤ V)
    (hB : IndexTheory.Donaldson.IsSignedStandard B) : B.HasUnitDiagonalization := by
  obtain ⟨ε, hε, e⟩ :=
    (isSignedStandard_iff_nonempty_constant_unit_diagonal_isometry B).mp hB
  exact ⟨Module.finrank ℤ V, fun _ => ε, fun _ => hε, e⟩

/-- Negating every diagonal coefficient negates the actual integral form. -/
theorem integralDiagonal_neg {n : ℕ} (d : Fin n → ℤ) :
    integralDiagonal (-d) = -integralDiagonal d := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  simp only [integralDiagonal_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib,
    LinearMap.neg_apply]

/-- Unit diagonalizability is independent of the common choice of sign. -/
theorem hasUnitDiagonalization_neg (B : LinearMap.BilinForm ℤ V)
    (hB : B.HasUnitDiagonalization) : (-B).HasUnitDiagonalization := by
  obtain ⟨n, d, hd, ⟨e⟩⟩ := hB
  refine ⟨n, -d, fun i => (hd i).neg, ?_⟩
  rw [integralDiagonal_neg]
  exact ⟨e.neg⟩

/-- A positive definite unit diagonalization is necessarily all positive. -/
theorem isStandard_of_positiveDefinite_of_hasUnitDiagonalization
    (B : LinearMap.BilinForm ℤ V) (hpos : IndexTheory.Donaldson.PositiveDefinite B)
    (hB : B.HasUnitDiagonalization) : IndexTheory.Donaldson.IsStandard B := by
  classical
  obtain ⟨n, d, hd, ⟨e⟩⟩ := hB
  have hd1 (i : Fin n) : d i = 1 := by
    let v := Pi.basisFun ℤ (Fin n) i
    have hv : v ≠ 0 := (Pi.basisFun ℤ (Fin n)).ne_zero i
    have he : e v ≠ 0 := by
      intro he
      apply hv
      apply e.toLinearEquiv.injective
      simpa only [IsometryEquiv.coe_toLinearEquiv, map_zero] using he
    have hp := hpos (e v) he
    rw [e.map_app] at hp
    change 0 < integralDiagonal d (Pi.basisFun ℤ (Fin n) i) (Pi.basisFun ℤ (Fin n) i) at hp
    simp only [integralDiagonal_basis_apply, ite_true] at hp
    rcases Int.isUnit_iff.mp (hd i) with h | h
    · exact h
    · omega
  have hdEq : d = fun _ => 1 := funext hd1
  rw [hdEq, integralDiagonal_one_eq_standardForm] at e
  exact ⟨n, e.symm.toLinearEquiv, fun x y => (e.symm.map_app y x).symm⟩

/-- On definite forms, unit diagonalizability is exactly the producer's
signed-standard condition. Mixed-sign diagonals cannot enter this interface. -/
theorem isSignedStandard_iff_hasUnitDiagonalization_of_isDefinite
    (B : LinearMap.BilinForm ℤ V) (hdef : IndexTheory.Donaldson.IsDefinite B) :
    IndexTheory.Donaldson.IsSignedStandard B ↔ B.HasUnitDiagonalization := by
  constructor
  · exact hasUnitDiagonalization_of_isSignedStandard B
  · intro h
    rcases hdef with hp | hn
    · exact Or.inl (isStandard_of_positiveDefinite_of_hasUnitDiagonalization B hp h)
    · exact Or.inr (isStandard_of_positiveDefinite_of_hasUnitDiagonalization (-B) hn
        (hasUnitDiagonalization_neg B h))

end LinearMap.BilinForm
