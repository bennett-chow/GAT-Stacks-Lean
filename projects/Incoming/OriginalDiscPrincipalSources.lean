/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPrincipal
import OriginalDiscClearRowSources

/-! # Affine inverse rows on a finite cover -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {M X : Scheme.{u}}

/-- Finite affine rows on the base, with support exactly the
isomorphism locus and direction on the entire preimage of each
principal piece given by the original model coordinates. -/
def nativeDiscFiniteRowsContract (p : M ⟶ X) : Prop :=
  ∀ {β : Type*} (U : β → X.Opens), (∀ b, IsAffineOpen (U b)) → (∀ t, ∃ b, t ∈ U b) →
    ∀ {ι : Type*} [Finite ι] (V : ι → M.Opens) (z : ∀ j, ι → Γ(M, V j)),
      nativeDiscCoordinateCover V z →
    ∃ (L : Type u) (_ : Fintype L) (a : L → β) (k : L → ι) (d : ∀ i, Γ(X, U (a i)))
      (h : ∀ i, p ⁻¹ᵁ X.basicOpen (d i) ≤ V (k i)) (c : ∀ i, ι → Γ(X, U (a i))),
      (∀ t : X, (∃ O : X.Opens, t ∈ O ∧ IsIso (p ∣_ O)) ↔
        ∃ i j, t ∈ X.basicOpen (c i j)) ∧
      ∀ i, IsIso (p ∣_ X.basicOpen (d i)) ∧ X.basicOpen (c i (k i)) = X.basicOpen (d i) ∧
        (∀ j, X.basicOpen (c i j) ≤ X.basicOpen (d i)) ∧
        let row := fun j => p.app (X.basicOpen (d i))
          (algebraMap Γ(X, U (a i)) Γ(X, X.basicOpen (d i)) (c i j))
        IsUnit (row (k i)) ∧
          ∀ j, row j = row (k i) * M.presheaf.map (homOfLE (h i)).op (z (k i) j)

/-- Apply the clearing result on all selected pieces. Each
distinguished entry detects the whole piece. The other entries
cannot introduce points outside the isomorphism locus. -/
theorem native_disc_finite_rows [TopologicalSpace.NoetherianSpace X] (p : M ⟶ X) :
    nativeDiscFiniteRowsContract p := by
  classical
  intro β U hU hu ι _ V z hz
  obtain ⟨L, hl, a, k, d, he, ho⟩ := native_disc_principal p U hU hu V hz.1
  have h (i) := (he i).2
  let w := fun i j => M.presheaf.map (homOfLE (h i)).op (z (k i) j)
  have hw (i) : w i (k i) = 1 := by unfold w; rw [hz.2.1, map_one]
  choose n c hc using fun i =>
    native_disc_clear_inverse p (U (a i)) (hU _) (d i) (he i).1 (k i) (w i) (hw i)
  refine ⟨L, hl, a, k, d, h, c, ?_, fun i => ⟨(he i).1, (hc i).2.2⟩⟩
  intro t
  rw [ho]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, k i, by rw [(hc i).2.2.1]; exact hi⟩
  · rintro ⟨i, j, hj⟩
    exact ⟨i, (hc i).2.2.2.1 j hj⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_finite_rows))

end DifferentialGeometry.PDE.RicciFlow
end
