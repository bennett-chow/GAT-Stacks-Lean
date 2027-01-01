/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSchemeGraph
import OriginalDiscSchemeRestrictionSources

/-! # Scheme isomorphism from the affine graph cover -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {M X : Scheme.{u}}

/-- Affine graph charts over one affine open on the base. Their
coordinates are the actual rational ratios in a common field. -/
def nativeDiscGraphCharts (p : M ⟶ X) (U : X.Opens)
    {K : Type*} [Field K] [Algebra Γ(X, U) K] {ι : Type*} (x : ι → K) : Prop :=
  ∃ V : ι → M.Opens, (∀ m, p m ∈ U → ∃ k, x k ≠ 0 ∧ m ∈ V k) ∧
    ∀ k, x k ≠ 0 → ∃ e : V k ≤ p ⁻¹ᵁ U, IsAffineOpen (V k) ∧
      letI := (p.appLE U (V k) e).hom.toAlgebra
      ∃ (z : ι → Γ(M, V k)) (f : Γ(M, V k) →ₐ[Γ(X, U)] K), Function.Injective f ∧
        (∀ j, f (z j) = x j / x k) ∧ Algebra.adjoin Γ(X, U) (Set.range z) = ⊤ ∧
        ∀ j, M.basicOpen (z j) = V k ⊓ V j

/-- At each base point with local projective ratios, the actual
morphism restricts to an isomorphism on a principal neighborhood. -/
def nativeDiscGraphIsoContract (p : M ⟶ X) : Prop :=
  ∀ (U : X.Opens) (hU : IsAffineOpen U) [IsNoetherianRing Γ(X, U)]
    {K : Type*} [Field K] [Algebra Γ(X, U) K] [IsFractionRing Γ(X, U) K]
    {ι : Type*} [Finite ι] (x : ι → K), (∃ j, x j = 1) → nativeDiscGraphCharts p U x →
    ∀ t : U, nativeDiscInverseGerm Γ(X, U) x (hU.primeIdealOf t).asIdeal →
      ∃ d : Γ(X, U), t.val ∈ X.basicOpen d ∧ IsIso (p ∣_ X.basicOpen d)

/-- One common entry d works on every member of the cover,
including charts with a different nonzero projective coordinate. -/
theorem native_disc_graph_iso (p : M ⟶ X) : nativeDiscGraphIsoContract p := by
  intro U hU _ K _ _ _ ι _ x hx hchart t ht
  obtain ⟨V, cover, charts⟩ := hchart
  obtain ⟨i, d, hi, hd, h⟩ :=
    native_disc_graph_open Γ(X, U) x hx _ (hU.primeIdealOf t).isPrime ht
  obtain ⟨e, hV, z, f, hf, hz, hgen, _⟩ := charts i hi
  refine ⟨d, ((native_disc_scheme_graph p).1 U hU t d).mpr hd,
    native_disc_scheme_restriction p U (V i) e d hU hV ?_ ?_⟩
  · intro m hm
    obtain ⟨k, hk, hm'⟩ := cover m (X.basicOpen_le d hm)
    obtain ⟨ek, hW, w, g, hg, hw, _, hw'⟩ := charts k hk
    let : Algebra Γ(X, U) Γ(M, V k) := (p.appLE U (V k) ek).hom.toAlgebra
    have hle : M.basicOpen (w i) ≤ V i := by rw [hw']; exact inf_le_right
    exact (native_disc_scheme_graph p).2 U (V k) (V i) ek d (w i) hW hle
      ((h _ g hg w).1 k hk hw) ⟨hm', hm⟩
  let : Algebra Γ(X, U) Γ(M, V i) := (p.appLE U (V i) e).hom.toAlgebra
  exact (h _ f hf z).2 hz hgen

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_graph_iso))

end DifferentialGeometry.PDE.RicciFlow
end
