/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGlobalRow

/-! # A positive power identity from scheme opens -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {M X : Scheme.{u}}

/-- On one affine open a containment of principal opens at all
scheme points gives a positive power identity of actual sections. -/
def nativeDiscRadicalContract (M : Scheme.{u}) : Prop :=
  ∀ (U : M.Opens), IsAffineOpen U → ∀ {ι : Type*} [Fintype ι]
    (e : Γ(M, U)) (z : ι → Γ(M, U)),
    (∀ t : M, t ∈ M.basicOpen e → ∃ j, t ∈ M.basicOpen (z j)) →
    ∃ (k : ℕ) (_ : 0 < k) (b : ι → Γ(M, U)), e ^ k = ∑ j, b j * z j

/-- Test every prime of the affine section ring. Multiplying
once more by the equation gives a strictly positive power
even in the unit-ideal case. -/
theorem native_disc_radical (M : Scheme.{u}) : nativeDiscRadicalContract M := by
  intro U hU ι _ e z ho
  let I := Ideal.span (Set.range z)
  have h : e ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro P ⟨hle, hp⟩
    let q : PrimeSpectrum Γ(M, U) := ⟨P, hp⟩
    let t : U := hU.isoSpec.inv q
    have ht : hU.primeIdealOf t = q := by
      change (hU.isoSpec.inv ≫ hU.isoSpec.hom) q = q
      rw [Iso.inv_hom_id]
      rfl
    have he (a : Γ(M, U)) : t.val ∈ M.basicOpen a ↔ a ∉ P := by
      rw [(native_disc_scheme_graph (𝟙 M)).1 U hU t a, ht]
    by_contra hn
    obtain ⟨j, hj⟩ := ho t.val ((he e).mpr hn)
    exact (he (z j)).mp hj (hle (Ideal.subset_span ⟨j, rfl⟩))
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp h
  have hn' : e ^ (n + 1) ∈ I := by
    rw [pow_succ']
    exact I.mul_mem_left e hn
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp hn'
  exact ⟨n + 1, Nat.succ_pos _, b, hb.symm⟩

end DifferentialGeometry.PDE.RicciFlow
end
