/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLogDenominator

/-! # Quasi-compact opens inside the isomorphism locus -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {M X : Scheme.{u}}

/-- Intersect with the entire isomorphism locus. No
Noetherian hypothesis on the model is required. -/
def nativeDiscIsoCompactContract (p : M ⟶ X) : Prop :=
  ∀ V : M.Opens, ∃ R : M.Opens, IsCompact (R : Set M) ∧
    ∀ y : M, y ∈ R ↔ y ∈ V ∧ ∃ O : X.Opens, p y ∈ O ∧ IsIso (p ∣_ O)

open Set

private lemma iso_compact_shrink (p : M ⟶ X) (y : M) (U : M.Opens) (hy : y ∈ U)
    (O : X.Opens) (ho : p y ∈ O) [IsIso (p ∣_ O)] :
    ∃ D : X.Opens, p y ∈ D ∧ p ⁻¹ᵁ D ≤ U := by
  let F := inv (p ∣_ O) ≫ (p ⁻¹ᵁ O).ι
  let B := F ⁻¹ᵁ U
  have he (m : p ⁻¹ᵁ O) : F ((p ∣_ O) m) = m.val := by
    change ((p ∣_ O) ≫ F) m = m.val
    unfold F
    rw [IsIso.hom_inv_id_assoc]
    rfl
  refine ⟨O.ι ''ᵁ B, ?_, ?_⟩
  · let t : p ⁻¹ᵁ O := ⟨y, ho⟩
    have ht : (p ∣_ O) t ∈ B := by
      change F ((p ∣_ O) t) ∈ U
      rw [he]
      exact hy
    have h := (O.mem_ι_image_iff (x := (p ∣_ O) t)).mpr ht
    rw [morphismRestrict_base_coe p O t] at h
    exact h
  intro m hm
  let t : p ⁻¹ᵁ O := ⟨m, O.ι_image_le B hm⟩
  have ht : ((p ∣_ O) t).val ∈ O.ι ''ᵁ B := by
    rw [morphismRestrict_base_coe p O t]
    exact hm
  have h : F ((p ∣_ O) t) ∈ U := O.mem_ι_image_iff.mp ht
  rw [he] at h
  exact h

/-- Pull back a finite subcover of the image. Each chosen
neighborhood has its entire inverse image in one original member. -/
theorem native_disc_iso_compact [TopologicalSpace.NoetherianSpace X] (p : M ⟶ X) :
    nativeDiscIsoCompactContract p := by
  intro V
  classical
  let S := {y : M | y ∈ V ∧ ∃ O : X.Opens, p y ∈ O ∧ IsIso (p ∣_ O)}
  have hs : IsOpen S := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro y ⟨hy, O, ho, hi⟩
    exact ⟨(V : Set M) ∩ (p ⁻¹ᵁ O : Set M), fun z hz => ⟨hz.1, O, hz.2, hi⟩,
      V.isOpen.inter (p ⁻¹ᵁ O).isOpen, hy, ho⟩
  refine ⟨⟨S, hs⟩, ?_, fun _ => Iff.rfl⟩
  change IsCompact S
  apply isCompact_iff_finite_subcover.mpr
  intro ι U hu hcov
  have h (y : S) : ∃ (i : ι) (D : X.Opens), p y.val ∈ D ∧
      ∀ z : M, p z ∈ D → z ∈ U i := by
    obtain ⟨i, hy⟩ := mem_iUnion.mp (hcov y.property)
    obtain ⟨O, ho, hi⟩ := y.property.2
    obtain ⟨D, hd, he⟩ := iso_compact_shrink p y.val ⟨U i, hu i⟩ hy O ho
    exact ⟨i, D, hd, fun _ hz => he hz⟩
  choose i D hd he using h
  obtain ⟨s, hsub⟩ := (TopologicalSpace.NoetherianSpace.isCompact (p '' S)).elim_finite_subcover
    (fun y : S => (D y : Set X)) (fun y => (D y).isOpen) (by
      rintro _ ⟨y, hy, rfl⟩
      exact mem_iUnion.mpr ⟨⟨y, hy⟩, hd _⟩)
  refine ⟨s.image i, ?_⟩
  intro z hz
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp (hsub (mem_image_of_mem p hz))
  exact mem_iUnion₂.mpr ⟨i y, Finset.mem_image_of_mem i hy, he y z hzy⟩

end DifferentialGeometry.PDE.RicciFlow
end
