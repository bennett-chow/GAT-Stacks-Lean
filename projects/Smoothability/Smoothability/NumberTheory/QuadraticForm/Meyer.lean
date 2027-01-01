/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.NumberTheory.QuadraticForm.HasseMinkowski
public import TauCeti.NumberTheory.LocalField.QuadraticForm.Isotropy
public import TauCeti.LinearAlgebra.QuadraticForm.Real

/-! # Meyer's theorem for rational indefinite quadratic forms -/

public section

open scoped TensorProduct
open IsDedekindDomain NumberField NumberField.InfinitePlace

namespace QuadraticForm

/-- A regular number-field form in at least five variables is isotropic when it
represents both signs at every real embedding. -/
theorem exists_ne_zero_isotropic_of_five_le_of_all_real_indefinite
    {K : Type} [Field K] [NumberField K]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) (h5 : 5 ≤ Module.finrank K V)
    (hpos : ∀ w : {w : InfinitePlace K // w.IsReal}, ∃ x : V,
      0 < embedding_of_isReal w.2 (Q x))
    (hneg : ∀ w : {w : InfinitePlace K // w.IsReal}, ∃ x : V,
      embedding_of_isReal w.2 (Q x) < 0) :
    ∃ x : V, x ≠ 0 ∧ Q x = 0 := by
  apply Q.not_anisotropic_iff_exists.mp
  apply Q.not_anisotropic_of_isLocallyIsotropic_of_three_le hQ (by omega)
  apply (isLocallyIsotropic_iff Q).mpr
  constructor
  · intro v
    let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    rw [atFinitePlace_def]
    apply (Q.baseChange (v.adicCompletion K)).not_anisotropic_of_five_le_finrank
      (Nondegenerate.baseChange hQ)
    simpa only [Module.finrank_baseChange] using h5
  · intro w
    let : Algebra K ℝ := (embedding_of_isReal w.2).toAlgebra
    let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    rw [atRealPlace_def]
    intro hani
    obtain ⟨xp, hxp⟩ := hpos w
    obtain ⟨xn, hxn⟩ := hneg w
    have hp : 0 < Q.baseChange ℝ (1 ⊗ₜ[K] xp) := by
      simpa only [QuadraticForm.baseChange_tmul, Algebra.smul_def, one_mul, mul_one,
        RingHom.algebraMap_toAlgebra] using hxp
    have hn : Q.baseChange ℝ (1 ⊗ₜ[K] xn) < 0 := by
      simpa only [QuadraticForm.baseChange_tmul, Algebra.smul_def, one_mul, mul_one,
        RingHom.algebraMap_toAlgebra] using hxn
    have hxp0 : (1 ⊗ₜ[K] xp : ℝ ⊗[K] V) ≠ 0 := by
      intro h
      simp [h] at hp
    have hxn0 : (1 ⊗ₜ[K] xn : ℝ ⊗[K] V) ≠ 0 := by
      intro h
      simp [h] at hn
    rcases (anisotropic_iff_posDef_or_negDef _).mp hani with h | h
    · exact (not_lt_of_gt (h _ hxn0)) hn
    · have hh := h _ hxp0
      simp only [_root_.neg_apply] at hh
      linarith

/-- A rational nondegenerate quadratic form in at least five variables which
represents both signs has a nonzero rational isotropic vector. -/
theorem exists_ne_zero_isotropic_of_five_le_of_indefinite
    {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (Q : QuadraticForm ℚ V) (hQ : Q.Nondegenerate) (h5 : 5 ≤ Module.finrank ℚ V)
    (hpos : ∃ x : V, 0 < Q x) (hneg : ∃ x : V, Q x < 0) :
    ∃ x : V, x ≠ 0 ∧ Q x = 0 := by
  apply Q.exists_ne_zero_isotropic_of_five_le_of_all_real_indefinite hQ h5
  · intro w
    obtain ⟨x, hx⟩ := hpos
    refine ⟨x, ?_⟩
    simpa using (show (0 : ℝ) < (Q x : ℝ) from by exact_mod_cast hx)
  · intro w
    obtain ⟨x, hx⟩ := hneg
    refine ⟨x, ?_⟩
    simpa using (show (Q x : ℝ) < 0 from by exact_mod_cast hx)

end QuadraticForm
