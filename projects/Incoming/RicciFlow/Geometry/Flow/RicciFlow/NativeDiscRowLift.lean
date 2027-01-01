/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Ideal.Quotient.Operations
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscRowIdeal

/-! # Two algebraic independence lifts -/
noncomputable section
open scoped nonZeroDivisors
namespace DifferentialGeometry.PDE.RicciFlow

variable (A : Type*) [CommRing A] {K : Type*} [Field K] [Algebra A K]
variable {ι : Type*}

/-- A tuple independent modulo q lifts twice, adjoining
d on the first lift and g on the second. -/
def nativeDiscRowLiftContract [Algebra ℂ A] : Prop :=
  ∀ (P q : Ideal A), P.IsPrime → P ≤ q →
    ∀ (d g : A), d ∈ q → d ∉ P → g ∈ P → g ≠ 0 →
    ∀ (n : ℕ) (z : Fin n → A),
      AlgebraicIndependent ℂ (Ideal.Quotient.mkₐ ℂ q ∘ z) →
      AlgebraicIndependent ℂ
        (fun b : Option (Option (Fin n)) => b.elim g (fun a => a.elim d z))

private lemma lift_one {R S : Type*} [CommRing R] [CommRing S] [IsDomain R]
    [Algebra ℂ R] [Algebra ℂ S] (f : R →ₐ[ℂ] S) (z : ι → R)
    (h : AlgebraicIndependent ℂ (f ∘ z)) (v : R) (hv : v ≠ 0) (hz : f v = 0) :
    AlgebraicIndependent ℂ (fun o : Option ι => o.elim v z) := by
  apply ((AlgebraicIndependent.of_comp f h).option_iff_transcendental v).mpr
  intro ha
  obtain ⟨b, hb, t, ht⟩ := ha.exists_nonzero_dvd (mem_nonZeroDivisors_iff_ne_zero.mpr hv)
  have hfb : f (b : R) = 0 := by
    change (b : R) = v * t at ht
    rw [ht, map_mul, hz, zero_mul]
  have hm : (b : R) ∈ (MvPolynomial.aeval z : MvPolynomial ι ℂ →ₐ[ℂ] R).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact b.property
  obtain ⟨p, hp⟩ := hm
  change MvPolynomial.aeval z p = (b : R) at hp
  have he : (MvPolynomial.aeval (f ∘ z) : MvPolynomial ι ℂ →ₐ[ℂ] S) =
      f.comp (MvPolynomial.aeval z) := by ext; simp
  have hp0 : p = 0 := h.eq_zero_of_aeval_eq_zero p (by rw [he, AlgHom.comp_apply, hp, hfb])
  apply hb
  apply Subtype.ext
  exact hp.symm.trans (by rw [hp0, map_zero]; rfl)

/-- First lift through the two quotients, then through the
original domain. Each nonzero element dies in the next quotient. -/
theorem native_disc_row_lift [IsDomain A] [Algebra ℂ A] : nativeDiscRowLiftContract A := by
  intro P q hp hpq d g hd hd' hg hg' n z hz
  let π := Ideal.Quotient.mkₐ ℂ P
  let f := Ideal.Quotient.factorₐ ℂ hpq
  have hn : π d ≠ 0 := fun he => hd' (Ideal.Quotient.eq_zero_iff_mem.mp he)
  have he : f (π d) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hd
  have hl := lift_one f (π ∘ z) hz (π d) hn he
  let y := fun a : Option (Fin n) => a.elim d z
  have hy : AlgebraicIndependent ℂ (π ∘ y) := by
    have h : π ∘ y = fun a : Option (Fin n) => a.elim (π d) (π ∘ z) := by
      funext a
      cases a <;> rfl
    exact h.symm ▸ hl
  exact lift_one π y hy g hg' (Ideal.Quotient.eq_zero_iff_mem.mpr hg)

end DifferentialGeometry.PDE.RicciFlow
end
