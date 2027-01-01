/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGermFaithful

/-! # A common isomorphism open for a composite -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open Set Filter DifferentialGeometry.ComplexDifferential
open scoped _root_.Topology ContDiff
namespace DifferentialGeometry.PDE.RicciFlow

/-- Restrict the second isomorphism so its full preimage is
inside the first. Keep the composite map and all three opens. -/
def nativeDiscCommonIsoContract : Prop :=
  ∀ {M X Z : Scheme.{0}} [IsIntegral X] (p : M ⟶ X) (π : X ⟶ Z)
    (O : X.Opens) (W : Z.Opens), Nonempty O → Nonempty W →
    IsIso (p ∣_ O) → IsIso (π ∣_ W) →
    ∃ D : Z.Opens, D ≤ W ∧ Nonempty (π ⁻¹ᵁ D) ∧ π ⁻¹ᵁ D ≤ O ∧
      IsIso (p ∣_ π ⁻¹ᵁ D) ∧ IsIso (π ∣_ D) ∧ IsIso ((p ≫ π) ∣_ D)

open private disc_shrink_iso from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPrincipal

/-- Transport the first open by the inverse on the second open.
The generic point verifies nonemptiness of the full preimage. -/
theorem native_disc_common_iso : nativeDiscCommonIsoContract := by
  intro M X Z _ p π O W hO hW hp hπ
  let F := inv (π ∣_ W) ≫ (π ⁻¹ᵁ W).ι
  let D := W.ι ''ᵁ (F ⁻¹ᵁ O)
  have hD : D ≤ W := W.ι_image_le _
  have h (x : X) (hx : x ∈ π ⁻¹ᵁ W) : x ∈ π ⁻¹ᵁ D ↔ x ∈ O := by
    let y : π ⁻¹ᵁ W := ⟨x, hx⟩
    have he : F ((π ∣_ W) y) = x := by
      change ((π ∣_ W) ≫ F) y = x
      unfold F
      rw [IsIso.hom_inv_id_assoc]
      rfl
    have hh : ((π ∣_ W) y).val ∈ D ↔ F ((π ∣_ W) y) ∈ O := W.mem_ι_image_iff
    rw [morphismRestrict_base_coe π W y, he] at hh
    exact hh
  have hsub : π ⁻¹ᵁ D ≤ O := fun x hx => (h x (hD hx)).mp hx
  have hw : Nonempty (π ⁻¹ᵁ W) := ⟨inv (π ∣_ W) (Classical.choice hW)⟩
  have h₁ : genericPoint X ∈ π ⁻¹ᵁ W :=
    ((genericPoint_spec X).mem_open_set_iff (π ⁻¹ᵁ W).isOpen).mpr (by simpa using hw)
  have h₂ : genericPoint X ∈ O :=
    ((genericPoint_spec X).mem_open_set_iff O.isOpen).mpr (by simpa using hO)
  have hi := disc_shrink_iso p hsub
  have hj := disc_shrink_iso π hD
  refine ⟨D, hD, ⟨⟨_, (h _ h₁).mpr h₂⟩⟩, hsub, hi, hj, ?_⟩
  rw [morphismRestrict_comp]
  exact IsIso.comp_isIso' hi hj

end DifferentialGeometry.PDE.RicciFlow
end
