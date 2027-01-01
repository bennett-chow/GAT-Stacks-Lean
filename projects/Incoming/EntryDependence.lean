/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ProjectedFactorInputs

/-! # Tangential rank from the inverse row -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Set Filter MeasureTheory ComplexManifold DifferentialGeometry
open ComplexManifold.PotentialCurrent
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.MixedTrace
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology

namespace MMPCheck.Projective


open DifferentialGeometry.PDE.RicciFlow
open scoped nonZeroDivisors

/-- Avoid the nonzero polynomials to obtain an independent tuple in
a quotient. The two strict prime inclusions would increase its length
twice, violating the transcendence degree bound. -/
theorem entry_dependence (A : Type*) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [Algebra ℂ A] {K : Type*} [Field K] [Algebra A K]
    [IsFractionRing A K] {l : ℕ} (x : Fin l → K) (n : ℕ) : EntryDependence A x n := by
  intro unit dim z
  by_contra! bad
  let ev := MvPolynomial.aeval z (R := ℂ)
  let S := (MvPolynomial (Fin (n + 1)) ℂ)⁰.map ev
  have disj : Disjoint (nativeDiscEntryIdeal A x : Set A) (S : Set A) := by
    apply Set.disjoint_left.mpr
    rintro _ hb ⟨P, hp, rfl⟩
    exact bad P (mem_nonZeroDivisors_iff_ne_zero.mp hp) hb
  obtain ⟨q, hq, sub, hd⟩ := (nativeDiscEntryIdeal A x).exists_le_prime_disjoint S disj
  have hi : AlgebraicIndependent ℂ (Ideal.Quotient.mkₐ ℂ q ∘ z) := by
    apply algebraicIndependent_iff.mpr
    intro P he
    by_contra hP
    have hs : ev P ∈ S := ⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr hP, rfl⟩
    refine Set.disjoint_left.mp hd ?_ hs
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Ideal.Quotient.mkₐ ℂ q (MvPolynomial.aeval z P) = 0
    rw [MvPolynomial.comp_aeval_apply]
    exact he
  obtain ⟨P, hp, lt, hsub, ⟨g, hg, hg'⟩, ⟨d, hd', hn'⟩⟩ :=
    native_disc_row_ideal A x unit q hq sub
  have lift := native_disc_row_lift A P q hp lt.le d g (sub hd') hn' (hsub hg) hg' _ z hi
  have hh := lift.lift_cardinalMk_le_trdeg.trans (Cardinal.lift_le.mpr dim)
  simp only [Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin,
    Cardinal.lift_natCast, Nat.cast_le] at hh
  omega

end MMPCheck.Projective
end
