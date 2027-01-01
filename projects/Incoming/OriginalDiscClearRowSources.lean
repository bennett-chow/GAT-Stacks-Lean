/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClearRow
import OriginalDiscProjBranchSources

/-! # Clearing inverse coordinates with exact direction -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {M X : Scheme.{u}}

/-- Clear the actual inverse coordinates along a principal
isomorphism. On the whole preimage the pulled row is the original
family times its distinguished, invertible component. -/
def nativeDiscClearInverseContract (p : M ⟶ X) : Prop :=
  ∀ (U : X.Opens), IsAffineOpen U → ∀ (d : Γ(X, U)), IsIso (p ∣_ X.basicOpen d) →
    ∀ {ι : Type*} [Finite ι] (k : ι) (z : ι → Γ(M, p ⁻¹ᵁ X.basicOpen d)), z k = 1 →
    ∃ (n : ℕ) (c : ι → Γ(X, U)),
      c k = d ^ (n + 1) ∧ (∀ j, d ∣ c j) ∧
      X.basicOpen (c k) = X.basicOpen d ∧
      (∀ j, X.basicOpen (c j) ≤ X.basicOpen d) ∧
      let row := fun j => p.app (X.basicOpen d)
        (algebraMap Γ(X, U) Γ(X, X.basicOpen d) (c j))
      IsUnit (row k) ∧ ∀ j, row j = row k * z j

private lemma disc_iso_sections (p : M ⟶ X) (W : X.Opens) [IsIso (p ∣_ W)] :
    IsIso (p.app W) := by
  have h : IsIso ((p ∣_ W).app ⊤) := inferInstance
  rw [← p.resLE_eq_morphismRestrict, p.resLE_app_top] at h
  rw [p.app_eq_appLE, ← isIso_comp_right_iff _ (p ⁻¹ᵁ W).topIso.inv,
    ← isIso_comp_left_iff W.topIso.hom]
  exact h

/-- Transport the original normalized coordinates to the
principal piece before clearing, then pull the equality back. -/
theorem native_disc_clear_inverse (p : M ⟶ X) : nativeDiscClearInverseContract p := by
  intro U hU d hi ι _ k z hz
  have := disc_iso_sections p (X.basicOpen d)
  let F := (asIso (p.app (X.basicOpen d))).commRingCatIsoToRingEquiv
  let w := fun j => F.symm (z j)
  have hw : w k = 1 := by simp [w, hz]
  obtain ⟨n, c, hk, hd, he, ho, hrow⟩ := native_disc_clear_row X U hU d k w hw
  refine ⟨n, c, hk, hd, he, ho, ?_⟩
  intro row
  constructor
  · have := hU.isLocalization_basicOpen d
    unfold row
    rw [hk, map_pow]
    exact ((IsLocalization.Away.algebraMap_isUnit d).pow _).map _
  intro j
  unfold row
  rw [hrow, map_mul]
  exact congrArg (_ * ·) (F.apply_symm_apply (z j))

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_clear_inverse))

end DifferentialGeometry.PDE.RicciFlow
end
