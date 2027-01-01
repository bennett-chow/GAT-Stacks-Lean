/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.NumberTheory.QuadraticForm.GlobalHilbert
public import TauCeti.NumberTheory.QuadraticForm.Global.Predicates
public import TauCeti.NumberTheory.QuadraticForm.Global.Operations
public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Basic

/-! # The ternary Hasse--Minkowski theorem from Brauer localization -/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace QuadraticMap

namespace QuadraticMap

/-- Multiplication by a nonzero scalar does not affect isotropy. -/
theorem anisotropic_smul_iff {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    (Q : QuadraticForm F M) {a : F} (ha : a ≠ 0) :
    (a • Q).Anisotropic ↔ Q.Anisotropic := by
  simp only [Anisotropic, _root_.smul_apply, smul_eq_mul, mul_eq_zero, ha, false_or]

end QuadraticMap

namespace QuadraticForm

variable {K : Type} [Field K] [NumberField K]

/-- Local isotropy is unchanged by multiplying a form by a nonzero global scalar. -/
theorem isLocallyIsotropic_smul_iff {V : Type*} [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) {a : K} (ha : a ≠ 0) :
    (a • Q).IsLocallyIsotropic ↔ Q.IsLocallyIsotropic := by
  simp only [isLocallyIsotropic_iff, atFinitePlace_smul, atRealPlace_smul]
  apply and_congr
  · apply forall_congr'
    intro v
    exact (anisotropic_smul_iff _ (by simpa using ha)).not
  · apply forall_congr'
    intro w
    exact (anisotropic_smul_iff _ (by simpa using ha)).not

/-- The normalized ternary form satisfies the Hasse principle over every number field. -/
theorem not_anisotropic_normalized_ternary_of_isLocallyIsotropic (a b : Kˣ)
    (h : IsLocallyIsotropic (weightedSumSquares K ![1, -(a : K), -(b : K)])) :
    ¬(weightedSumSquares K ![1, -(a : K), -(b : K)]).Anisotropic := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  apply (TauCeti.hilbertSymbol_eq_one_iff_not_anisotropic_weightedSumSquares a b).mp
  obtain ⟨hf, hr⟩ := (isLocallyIsotropic_iff _).mp h
  apply TauCeti.hilbertSymbol_eq_one_of_forall_local a b
  · intro v
    have : CharZero (v.adicCompletion K) :=
      charZero_of_injective_algebraMap (algebraMap K _).injective
    let : Invertible (2 : v.adicCompletion K) := invertibleOfNonzero two_ne_zero
    apply (TauCeti.hilbertSymbol_eq_one_iff_not_anisotropic_weightedSumSquares _ _).mpr
    have hv := (QuadraticMap.Equivalent.anisotropic_iff
      ⟨atFinitePlaceWeightedSumSquares v ![1, -(a : K), -(b : K)]⟩).not.mp (hf v)
    have heq : (fun i : Fin 3 => algebraMap K (v.adicCompletion K)
        (![1, -(a : K), -(b : K)] i)) =
        ![1, -(v.unitAtFinitePlace a : v.adicCompletion K),
          -(v.unitAtFinitePlace b : v.adicCompletion K)] := by
      ext i
      fin_cases i <;> simp
    rwa [heq] at hv
  · intro w
    apply (TauCeti.hilbertSymbol_eq_one_iff_not_anisotropic_weightedSumSquares _ _).mpr
    have hw := (QuadraticMap.Equivalent.anisotropic_iff
      ⟨atRealPlaceWeightedSumSquares w ![1, -(a : K), -(b : K)]⟩).not.mp (hr w)
    have heq : (fun i : Fin 3 => embedding_of_isReal w.2
        (![1, -(a : K), -(b : K)] i)) =
        ![1, -(TauCeti.unitAtRealPlace w a : ℝ), -(TauCeti.unitAtRealPlace w b : ℝ)] := by
      ext i
      fin_cases i <;> simp
    rwa [heq] at hw

/-- Every regular diagonal ternary form over a number field satisfies Hasse--Minkowski. -/
theorem not_anisotropic_presented_ternary_of_isLocallyIsotropic
    (p : TauCeti.RegularFormPresentation K) (hp : p.1 = 3)
    (h : (TauCeti.presentedForm p).IsLocallyIsotropic) :
    ¬(TauCeti.presentedForm p).Anisotropic := by
  obtain ⟨n, w⟩ := p
  dsimp only at hp
  subst n
  let a : Kˣ := -(w 1 / w 0)
  let b : Kˣ := -(w 2 / w 0)
  let T := weightedSumSquares K ![1, -(a : K), -(b : K)]
  have heq : TauCeti.presentedForm ⟨3, w⟩ = (w 0 : K) • T := by
    rw [TauCeti.presentedForm_eq_weightedSumSquares_coe]
    ext x
    simp [T, a, b, weightedSumSquares_apply, Fin.sum_univ_succ]
    field_simp
  rw [heq] at h ⊢
  rw [anisotropic_smul_iff _ (w 0).ne_zero]
  exact not_anisotropic_normalized_ternary_of_isLocallyIsotropic a b
    ((isLocallyIsotropic_smul_iff T (w 0).ne_zero).mp h)

end QuadraticForm
