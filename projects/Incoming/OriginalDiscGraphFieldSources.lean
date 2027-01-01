/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGraphField
import OriginalDiscStalkRatiosSources

/-! # Compatible chart injections into the base function field -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {M X : Scheme.{u}}

/-- The actual base function field is a fraction field on every
nonempty affine chart and receives compatible source chart injections. -/
def nativeDiscGraphInjectionsContract [IsIntegral M] [IsIntegral X] (p : M ⟶ X) : Prop :=
  ∀ W : X.Opens, Nonempty W → IsIso (p ∣_ W) →
    ∃ F : M.functionField ≃+* X.functionField,
      ∀ (U : X.Opens) [Nonempty U], IsAffineOpen U →
        IsFractionRing Γ(X, U) X.functionField ∧
        ∀ (V : M.Opens) [Nonempty V] (e : V ≤ p ⁻¹ᵁ U),
          letI := (p.appLE U V e).hom.toAlgebra
          ∃ f : Γ(M, V) →ₐ[Γ(X, U)] X.functionField, Function.Injective f ∧
            ∀ z, f z = F (M.germToFunctionField V z)

/-- All the affine chart algebras inject compatibly into the same
base function field by the same equivalence applied to their germs. -/
theorem native_disc_graph_injections [IsIntegral M] [IsIntegral X] (p : M ⟶ X) :
    nativeDiscGraphInjectionsContract p := by
  intro W hw hi
  obtain ⟨F, hF⟩ := native_disc_graph_field p W hw hi
  refine ⟨F, ?_⟩
  intro U _ hU
  refine ⟨functionField_isFractionRing_of_isAffineOpen X U hU, ?_⟩
  intro V _ e
  let : Algebra Γ(X, U) Γ(M, V) := (p.appLE U V e).hom.toAlgebra
  let f : Γ(M, V) →ₐ[Γ(X, U)] X.functionField :=
    { F.toRingHom.comp (M.germToFunctionField V).hom with
      commutes' := hF U V e }
  exact ⟨f, F.injective.comp (M.germToFunctionField_injective V), fun _ => rfl⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_graph_injections))

end DifferentialGeometry.PDE.RicciFlow
end
