/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu connected-fiber argument.
-/
import ReesForms

/-! # Multiplication and the irrelevant ideal in the two Rees indices -/

noncomputable section
namespace MMPCheck
open Polynomial
open scoped Pointwise

variable {R : Type*} [CommRing R] {I A : Ideal R}

/-- A form of degree n in filtration degree zero. -/
def baseForm (I : Ideal R) {A : Ideal R} {n : ℕ} {x : R} (hx : x ∈ A ^ n) : Forms I A :=
  oneForm (I := I) (k := 0) (n := n) (x := x) (by simpa using hx)

private theorem baseForm_zero (I A : Ideal R) :
    baseForm I (A := A) (n := 0) (x := 1) (by simp) = 1 := by
  apply Subtype.ext
  simp only [baseForm, oneForm, monomial_zero_left, Subalgebra.coe_one]
  rw [← C_1]
  congr 1

theorem base_form_mul {k n s : ℕ} {x y : R} (hx : x ∈ I ^ k * A ^ n)
    (hy : y ∈ A ^ s) (he : x * y ∈ I ^ k * A ^ (n + s)) :
    oneForm hx * baseForm I hy = oneForm he := by
  apply Subtype.ext
  simp only [oneForm, baseForm, Subalgebra.coe_mul, monomial_mul_monomial, add_zero]
  congr 1
  exact Subtype.ext (monomial_mul_monomial _ _ _ _)

theorem base_form_mul_left {k n s : ℕ} {x y : R} (hx : x ∈ I ^ k * A ^ n)
    (hy : y ∈ A ^ s) (he : y * x ∈ I ^ k * A ^ (s + n)) :
    baseForm I hy * oneForm hx = oneForm he := by
  apply Subtype.ext
  simp only [oneForm, baseForm, Subalgebra.coe_mul, monomial_mul_monomial, zero_add]
  congr 1
  exact Subtype.ext (monomial_mul_monomial _ _ _ _)

theorem base_form_product (I : Ideal R) {n s : ℕ} {x y : R} (hx : x ∈ A ^ n)
    (hy : y ∈ A ^ s) (he : x * y ∈ A ^ (n + s)) :
    baseForm I hx * baseForm I hy = baseForm I he :=
  base_form_mul (by simpa using hx) hy (by simpa using he)

theorem coeff_base_product (v : Forms I A) {s : ℕ} {y : R} (hy : y ∈ A ^ s)
    (k n : ℕ) : formCoeff (v * baseForm I hy) k (n + s) = formCoeff v k n * y := by
  simp only [formCoeff, baseForm, oneForm, Subalgebra.coe_mul, coeff_mul_monomial_zero,
    coeff_mul_monomial]

theorem form_coeff_subtract (v w : Forms I A) (k n : ℕ) :
    formCoeff (v - w) k n = formCoeff v k n - formCoeff w k n := by
  simp only [formCoeff, Subalgebra.coe_sub, coeff_sub]

def linearForm (I : Ideal R) {A : Ideal R} (x : A) : Forms I A :=
  baseForm I (A := A) (n := 1) (x := x.val) (by simp)

/-- The irrelevant ideal, using the original projective grading. -/
def irrelevantForms (I A : Ideal R) : Ideal (Forms I A) :=
  Ideal.span (Set.range (linearForm I (A := A)))

/-- It suffices to test multiplication by the pure forms of degree s. -/
theorem irrelevant_test (I A : Ideal R) (s : ℕ) (U : Ideal (Forms I A))
    (hU : ∀ z : R, ∀ hz : z ∈ A ^ s, baseForm I hz ∈ U) :
    irrelevantForms I A ^ s ≤ U := by
  induction s generalizing U with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    have hm := hU 1 (by simp)
    rwa [baseForm_zero] at hm
  | succ n ih =>
    let V := Ideal.span (Set.range fun x : ↥(A ^ n) => baseForm I x.property)
    have hV : irrelevantForms I A ^ n ≤ V :=
      ih V fun z hz => Ideal.subset_span ⟨⟨z, hz⟩, rfl⟩
    rw [pow_succ]
    refine (Ideal.mul_mono_left hV).trans ?_
    unfold V irrelevantForms
    rw [Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
    have hy : y.val ∈ A ^ 1 := by simp
    have he : x.val * y.val ∈ A ^ (n + 1) := by
      rw [pow_succ]
      exact Ideal.mul_mem_mul x.property y.property
    change baseForm I x.property * baseForm I hy ∈ U
    rw [base_form_product I x.property hy he]
    exact hU _ he

private theorem pure_in_power (I : Ideal R) {n : ℕ} (x : R) (hx : x ∈ A ^ n) :
    baseForm I hx ∈ irrelevantForms I A ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h : x ∈ A ^ n * A := by rwa [← pow_succ]
    revert hx
    induction h using Submodule.mul_induction_on' with
    | mem_mul_mem u hu v hv =>
      intro he
      have hv' : v ∈ A ^ 1 := by simpa using hv
      have hlin : baseForm I hv' ∈ irrelevantForms I A :=
        Ideal.subset_span ⟨⟨v, hv⟩, rfl⟩
      rw [← base_form_product I hu hv' he, pow_succ]
      exact Ideal.mul_mem_mul (ih _ hu) hlin
    | add a ha b hb hi hj =>
      intro he
      have ha' : a ∈ A ^ (n + 1) := by rwa [pow_succ]
      have hb' : b ∈ A ^ (n + 1) := by rwa [pow_succ]
      have hsum := (irrelevantForms I A ^ (n + 1)).add_mem (hi ha') (hj hb')
      unfold baseForm at hsum ⊢
      rwa [form_add] at hsum

/-- Filtration degree need not be bounded for membership in a high power. -/
theorem mixed_in_power {k n : ℕ} {x : R} (hx : x ∈ I ^ k * A ^ n) :
    oneForm hx ∈ irrelevantForms I A ^ n := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem r hr u hu =>
    have hr' : r ∈ I ^ k * A ^ 0 := by simpa using hr
    have e : r * u ∈ I ^ k * A ^ (0 + n) := by
      rw [zero_add]
      exact Ideal.mul_mem_mul hr hu
    have hm := (irrelevantForms I A ^ n).mul_mem_left (oneForm hr') (pure_in_power I _ hu)
    rw [base_form_mul hr' hu e] at hm
    simpa only [Nat.zero_add] using hm
  | add a ha b hb hi hj =>
    have hm := (irrelevantForms I A ^ n).add_mem hi hj
    rwa [form_add] at hm

end MMPCheck
end
