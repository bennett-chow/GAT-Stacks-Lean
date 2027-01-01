/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscRowLift
import OriginalDiscRowIdealSources

/-! # Polynomial restriction on the exceptional image -/
noncomputable section
open scoped nonZeroDivisors
namespace DifferentialGeometry.PDE.RicciFlow

variable (A : Type*) [CommRing A] {K : Type*} [Field K] [Algebra A K]
variable {ι : Type*}

/-- Any n regular functions satisfy a nontrivial relation modulo
the entry ideal on an affine target of dimension at most n+1.
The empty tuple is allowed. -/
def nativeDiscRowRelationContract [Algebra ℂ A] (x : ι → K) : Prop :=
  (∃ i, x i = 1) →
    ∀ n : ℕ, Algebra.trdeg ℂ A ≤ ↑(n + 1) →
    ∀ z : Fin n → A, ∃ f : MvPolynomial (Fin n) ℂ,
      f ≠ 0 ∧ MvPolynomial.aeval z f ∈ nativeDiscEntryIdeal A x

/-- More independent functions than the dimension would result
if no nonzero polynomial vanished modulo the cleared entries. -/
theorem native_disc_row_relation [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [IsFractionRing A K] [Finite ι] [Algebra ℂ A] (x : ι → K) :
    nativeDiscRowRelationContract A x := by
  intro hx n hn z
  by_contra! h
  let R := MvPolynomial (Fin n) ℂ
  let e : R →ₐ[ℂ] A := MvPolynomial.aeval z
  let S := (nonZeroDivisors R).map e.toMonoidHom
  have hS : Disjoint (nativeDiscEntryIdeal A x : Set A) (S : Set A) := by
    apply Set.disjoint_left.mpr
    rintro _ hb ⟨f, hf, rfl⟩
    exact h f (mem_nonZeroDivisors_iff_ne_zero.mp hf) hb
  obtain ⟨P, q, hp, _, _, hlt, _, hs, ⟨g, hg, hg'⟩, d, hd, hd'⟩ :=
    native_disc_row_chain A x hx S hS
  let π := Ideal.Quotient.mkₐ ℂ q
  have hi : AlgebraicIndependent ℂ (π ∘ z) := by
    refine algebraicIndependent_iff.mpr ?_
    intro f hf
    by_contra hf'
    have he : MvPolynomial.aeval (π ∘ z) = π.comp e := by ext; simp [e]
    rw [he, AlgHom.comp_apply] at hf
    have hm : e f ∈ q := Ideal.Quotient.eq_zero_iff_mem.mp hf
    exact Set.disjoint_left.mp hs hm ⟨f, mem_nonZeroDivisors_iff_ne_zero.mpr hf', rfl⟩
  have hl := native_disc_row_lift A P q hp hlt.le d g hd hd' hg hg' n z hi
  have hh := hl.lift_cardinalMk_le_trdeg.trans (Cardinal.lift_le.mpr hn)
  simp only [Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin,
    Cardinal.lift_natCast, Nat.cast_le] at hh
  omega

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_row_relation))

end DifferentialGeometry.PDE.RicciFlow
end
