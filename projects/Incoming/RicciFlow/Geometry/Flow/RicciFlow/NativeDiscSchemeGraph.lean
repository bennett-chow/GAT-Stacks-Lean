/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSchemeRestriction

/-! # Prime membership and principal chart containment -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {M X : Scheme.{u}}

/-- Recover basic open membership at the actual prime and turn
the ideal calculation on any source chart into open containment. -/
def nativeDiscSchemeGraphContract (p : M ⟶ X) : Prop :=
  (∀ (U : X.Opens) (hU : IsAffineOpen U) (t : U) (d : Γ(X, U)),
    t.val ∈ X.basicOpen d ↔ d ∉ (hU.primeIdealOf t).asIdeal) ∧
  ∀ (U : X.Opens) (W V : M.Opens) (e : W ≤ p ⁻¹ᵁ U) (d : Γ(X, U)) (s : Γ(M, W)),
    IsAffineOpen W → M.basicOpen s ≤ V →
    (∀ P : Ideal Γ(M, W), p.appLE U W e d ∉ P → s ∉ P) →
    W ⊓ p ⁻¹ᵁ X.basicOpen d ≤ V

private lemma prime_test (U : X.Opens) (hU : IsAffineOpen U) (t : U) (d : Γ(X, U)) :
    t.val ∈ X.basicOpen d ↔ d ∉ (hU.primeIdealOf t).asIdeal := by
  rw [← PrimeSpectrum.mem_basicOpen]
  change t ∈ U.ι ⁻¹ᵁ X.basicOpen d ↔ t ∈ U.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen d
  rw [Scheme.Opens.toSpecΓ_preimage_basicOpen]

/-- A prime avoiding the base entry must also avoid the chosen
coordinate on this chart. Test at the prime of the very same point. -/
theorem native_disc_scheme_graph (p : M ⟶ X) :
    nativeDiscSchemeGraphContract p := by
  refine ⟨prime_test, ?_⟩
  intro U W V e d s hW hV h
  rw [← Scheme.basicOpen_appLE p W U e d]
  intro m hm
  have hw : m ∈ W := M.basicOpen_le _ hm
  exact hV ((prime_test W hW ⟨m, hw⟩ s).mpr
    (h _ ((prime_test W hW ⟨m, hw⟩ _).mp hm)))

end DifferentialGeometry.PDE.RicciFlow
end
