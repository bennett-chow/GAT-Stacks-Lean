/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Algebra.Polynomial.CancelLeads
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Algebra.MvPolynomial.Equiv
import RicciFlow.Geometry.Flow.RicciFlow.NativeDensityPower

/-! # A single equation over the contracted ideal -/
noncomputable section
namespace DifferentialGeometry.PDE.RicciFlow
open Polynomial

/-- At a base zero, either every last coordinate works or one equation
works wherever its leading coefficient survives specialization. -/
def nativeLeadingRootContract : Prop :=
  ∀ {A : Type*} [CommRing A] (I : Ideal (Polynomial A)),
    let J := Ideal.comap (C : A →+* Polynomial A) I
    (∀ Q ∈ I, ∀ n, Q.coeff n ∈ J) ∨
    ∃ P ∈ I, 0 < P.natDegree ∧ P.leadingCoeff ∉ J ∧
      ∀ (σ : A →+* ℂ) (z : ℂ), (∀ b ∈ J, σ b = 0) →
        σ P.leadingCoeff ≠ 0 → (P.map σ).eval z = 0 →
        ∀ Q ∈ I, (Q.map σ).eval z = 0

private theorem map_zero_of_coeff_mem {A : Type*} [CommRing A]
    (J : Ideal A) (σ : A →+* ℂ) (hσ : ∀ b ∈ J, σ b = 0)
    (Q : Polynomial A) (h : ∀ n, Q.coeff n ∈ J) : Q.map σ = 0 := by
  ext n
  rw [coeff_map, coeff_zero, hσ _ (h n)]

/-- Choose least degree before specializing. Cancelling the leading terms
inside the ideal uses no division in its coefficient ring. -/
theorem native_leading_root : nativeLeadingRootContract := by
  classical
  intro A _ I J
  by_cases hall : ∀ Q ∈ I, ∀ n, Q.coeff n ∈ J
  · exact Or.inl hall
  right
  let bad (d : ℕ) := ∃ P ∈ I, P.natDegree = d ∧ ∃ n, P.coeff n ∉ J
  have hex : ∃ d, bad d := by
    push Not at hall
    obtain ⟨P, hP, n, hn⟩ := hall
    exact ⟨_, P, hP, rfl, n, hn⟩
  obtain ⟨P, hP, hd, n, hn⟩ := Nat.find_spec hex
  have lower (Q : Polynomial A) (hQ : Q ∈ I) (hlt : Q.natDegree < P.natDegree) :
      ∀ i, Q.coeff i ∈ J := by
    intro i
    by_contra hi
    exact Nat.find_min hex (hlt.trans_eq hd) ⟨Q, hQ, rfl, i, hi⟩
  have ha : P.leadingCoeff ∉ J := by
    intro ha
    have hi : n ≠ P.natDegree := by
      rintro rfl
      exact hn ha
    have hmon : C P.leadingCoeff * X ^ P.natDegree ∈ I := I.mul_mem_right _ ha
    have he : P.eraseLead ∈ I := by
      have he := I.sub_mem hP hmon
      rwa [← eq_sub_iff_add_eq.mpr (eraseLead_add_C_mul_X_pow P)] at he
    apply hn
    rw [← eraseLead_coeff_of_ne n hi]
    rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero P with h | h
    · exact lower _ he h n
    · rw [h, coeff_zero]
      exact J.zero_mem
  have hd0 : 0 < P.natDegree := by
    by_contra! h
    apply ha
    change C P.leadingCoeff ∈ I
    rw [leadingCoeff, Nat.eq_zero_of_le_zero h,
      ← eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)]
    exact hP
  refine ⟨P, hP, hd0, ha, ?_⟩
  intro σ z hσ hne hroot Q hQ
  induction Q using WellFounded.induction (measure (fun Q : Polynomial A => Q.natDegree)).wf with
  | h Q ih =>
    rcases lt_or_ge Q.natDegree P.natDegree with hlt | hge
    · rw [map_zero_of_coeff_mem J σ hσ Q (lower Q hQ hlt), eval_zero]
    have hc : P.cancelLeads Q ∈ I := I.sub_mem (I.mul_mem_left _ hQ) (I.mul_mem_left _ hP)
    have hh := ih _ (natDegree_cancelLeads_lt_of_natDegree_le_natDegree hge
      (hd0.trans_le hge)) hc
    rw [cancelLeads, Nat.sub_eq_zero_of_le hge, pow_zero, mul_one, Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_mul, map_C, eval_sub, eval_mul, eval_mul, eval_C,
      hroot, mul_zero, sub_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left hne

end DifferentialGeometry.PDE.RicciFlow
end
