/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu connected-fiber argument.
-/
import ReesLayer
import PowerSeparation
import Mathlib.Algebra.Module.Submodule.Union

/-! # One linear form at both points and on all layers -/

noncomputable section
namespace MMPCheck

variable (K : Type*) [Field K] {R : Type*} [CommRing R] [Algebra K R]
    {I A : Ideal R}

private def badLinearForms (Q : Ideal (Forms I A)) : Submodule K A where
  carrier := {u | linearForm I u ∈ Q}
  zero_mem' := by
    change linearForm I (0 : A) ∈ Q
    have e : linearForm I (0 : A) = 0 := by
      apply Subtype.ext
      simp only [linearForm, baseForm, oneForm, Submodule.coe_zero, Subalgebra.coe_zero]
      have he : (⟨Polynomial.monomial 1 (0 : R), by simp⟩ : reesAlgebra A) = 0 :=
        Subtype.ext (by simp)
      rw [he, map_zero]
    rw [e]
    exact Q.zero_mem
  add_mem' := by
    intro x y hx hy
    change linearForm I x ∈ Q at hx
    change linearForm I y ∈ Q at hy
    change linearForm I (x + y) ∈ Q
    have he := Q.add_mem hx hy
    unfold linearForm baseForm at he ⊢
    rwa [form_add] at he
  smul_mem' := by
    intro c x hx
    change linearForm I x ∈ Q at hx
    change linearForm I (c • x) ∈ Q
    have hc : algebraMap K R c ∈ A ^ 0 := by simp
    have hu : x.val ∈ A ^ 1 := by simp
    have hm : x.val * algebraMap K R c ∈ A ^ (1 + 0) :=
      (A ^ 1).mul_mem_right _ hu
    have hev : x.val * algebraMap K R c = (c • x).val := by
      rw [mul_comm, ← Algebra.smul_def]
      rfl
    have he := Q.mul_mem_right (baseForm I hc) hx
    rw [linearForm, base_form_product I hu hc hm] at he
    simp only [Nat.add_zero, hev] at he
    exact he

private def pointForms (p : FiberPrime I A) : Submodule K A :=
  (Submodule.comap A.subtype (p.vanish 1)).restrictScalars K

private theorem point_not_top (p : FiberPrime I A)
    (hp : ∃ x ∈ A, x ∉ p.vanish 1) : pointForms K p ≠ ⊤ := by
  obtain ⟨x, hx, h⟩ := hp
  intro eq
  have h' : (⟨x, hx⟩ : A) ∈ pointForms K p := by rw [eq]; trivial
  exact h h'

/-- Avoid the two point kernels and the finite set of bad subspaces over
the ground field. Choose the common degree only after this choice. -/
theorem choose_linear_form [Infinite K] [IsNoetherianRing R]
    (p q : FiberPrime I A) (hp : ∃ x ∈ A, x ∉ p.vanish 1)
    (hq : ∃ x ∈ A, x ∉ q.vanish 1) :
    ∃ (h : R) (d : ℕ), h ∈ A ∧ h ∉ p.vanish 1 ∧ h ∉ q.vanish 1 ∧
      LayerInjective I A h d ∧ LayerSaturated I A h d := by
  obtain ⟨bad, hf, avoid, enough⟩ := layer_estimates I A
  have : Finite bad := hf.to_subtype
  let S : (↥bad ⊕ Bool) → Submodule K A :=
    Sum.elim (fun Q => badLinearForms K Q.val)
      (fun b => if b then pointForms K p else pointForms K q)
  have proper : ∀ i, S i ≠ ⊤ := by
    rintro (Q | b)
    · intro he
      apply avoid Q.val Q.property
      rw [irrelevantForms, Ideal.span_le]
      rintro _ ⟨x, rfl⟩
      exact (show x ∈ S (.inl Q) from by rw [he]; trivial)
    · cases b
      · exact point_not_top K q hq
      · exact point_not_top K p hp
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top S proper
  obtain ⟨d, hinj, hsat⟩ := enough x fun Q hQ => hx (.inl ⟨Q, hQ⟩)
  exact ⟨x.val, d, x.property, hx (.inr true), hx (.inr false), hinj, hsat⟩

end MMPCheck
end
