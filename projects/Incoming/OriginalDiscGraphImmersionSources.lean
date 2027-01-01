/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGraphImmersion
import OriginalDiscGraphSpanSources

/-! # The inverse locus from the ambient coordinates -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {M X : Scheme.{u}}

/-- The inverse locus for a closed embedding into an ambient
coordinate space. Use one tuple on all affine charts of the base. -/
def nativeDiscEmbeddedLocusContract [IsIntegral M] [IsIntegral X] (p : M ⟶ X) : Prop :=
  ∀ {S P : Scheme.{u}} [IsAffine S] (f : X ⟶ S) [IsSeparated f]
    (g : P ⟶ S) (i : M ⟶ P) [IsClosedImmersion i], p ≫ f = i ≫ g →
    ∀ W : X.Opens, Nonempty W → IsIso (p ∣_ W) →
    ∀ {ι : Type*} [Finite ι] (V : ι → P.Opens) (z : ∀ k, ι → Γ(P, V k)),
      nativeDiscCoordinateCover V z →
      (∀ k, IsAffineOpen (V k) ∧
        letI := (g.appLE ⊤ (V k) (by simp)).hom.toAlgebra
        Algebra.adjoin Γ(S, ⊤) (Set.range (z k)) = ⊤) →
      ∃ x : ι → X.functionField, (∃ k, x k = 1) ∧ (∀ k, x k ≠ 0 ↔ Nonempty (i ⁻¹ᵁ V k)) ∧
        ∀ (U : X.Opens) (hU : IsAffineOpen U) [IsNoetherianRing Γ(X, U)] (t : U),
          letI : Nonempty U := ⟨t⟩
          nativeDiscGraphCharts p U x ∧
          (nativeDiscInverseGerm Γ(X, U) x (hU.primeIdealOf t).asIdeal ↔
            ∃ O : X.Opens, t.val ∈ O ∧ IsIso (p ∣_ O))

/-- Use only the ambient coordinates and the given closed embedding.
Both the common graph and its locus statement refer to p itself. -/
theorem native_disc_embedded_locus [IsIntegral M] [IsIntegral X] (p : M ⟶ X) :
    nativeDiscEmbeddedLocusContract p := by
  intro S P _ f _ g i hi he W hw ho ι _ V z hc hg
  let Y := fun k => i ⁻¹ᵁ V k
  let w := fun k j => i.app (V k) (z k j)
  obtain ⟨hY, hy⟩ := native_disc_graph_immersion i hi g (p ≫ f) he V z hc hg
  have ht := native_disc_graph_generation p f Y w fun k _ => hy k
  obtain ⟨x, hx, hn, h⟩ := native_disc_graph_presentation p W hw ho Y w hY ht
  refine ⟨x, hx, hn, ?_⟩
  intro U hU _ t
  have : Nonempty U := ⟨t⟩
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  exact ⟨h U hU, native_disc_graph_locus p U hU x hx (h U hU) t⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_embedded_locus))

end DifferentialGeometry.PDE.RicciFlow
end
