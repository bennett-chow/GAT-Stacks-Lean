/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSchemeRestriction
import OriginalDiscInversePatchSources

/-! # The actual inverse on a principal chart -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {M X : Scheme.{u}}

/-- Recover an actual restricted scheme isomorphism from generating
coordinates on an affine graph chart over the chosen principal open. -/
def nativeDiscSchemePatchContract (p : M ⟶ X) : Prop :=
  ∀ (U : X.Opens) (V : M.Opens) (e : V ≤ p ⁻¹ᵁ U) (d : Γ(X, U)),
    IsAffineOpen U → IsAffineOpen V → p ⁻¹ᵁ X.basicOpen d ≤ V →
    letI := (p.appLE U V e).hom.toAlgebra
    ∀ {ι : Type*} (z : ι → Γ(M, V)), Function.Injective (p.appLE U V e) →
      Algebra.adjoin Γ(X, U) (Set.range z) = ⊤ →
      (∀ j, ∃ r : Γ(X, U), z j * p.appLE U V e d = p.appLE U V e r) →
      IsIso (p ∣_ X.basicOpen d)

/-- Use the generically injective chart and its generating coordinates
to recover the scheme isomorphism on the full preimage. -/
theorem native_disc_scheme_patch (p : M ⟶ X) :
    nativeDiscSchemePatchContract p := by
  intro U V e d hU hV hle ι z hf hz hd
  let : Algebra Γ(X, U) Γ(M, V) := (p.appLE U V e).hom.toAlgebra
  exact native_disc_scheme_restriction p U V e d hU hV hle
    (native_disc_inverse_patch Γ(X, U) z d hf hz hd)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_scheme_patch))

end DifferentialGeometry.PDE.RicciFlow
end
