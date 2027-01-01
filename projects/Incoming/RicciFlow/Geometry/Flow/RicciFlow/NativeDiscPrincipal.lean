/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.NoetherianSpace
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClearRow

/-! # Finite principal pieces for the isomorphism locus -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {M X : Scheme.{u}}

/-- Choose finitely many principal isomorphisms. Each full
preimage lies inside one chosen chart on the model. -/
def nativeDiscPrincipalContract (p : M ⟶ X) : Prop :=
  ∀ {β : Type*} (U : β → X.Opens), (∀ b, IsAffineOpen (U b)) → (∀ t, ∃ b, t ∈ U b) →
    ∀ {ι : Type*} (V : ι → M.Opens), (∀ m, ∃ j, m ∈ V j) →
    ∃ (L : Type u) (_ : Fintype L) (a : L → β) (k : L → ι) (d : ∀ i, Γ(X, U (a i))),
      (∀ i, IsIso (p ∣_ X.basicOpen (d i)) ∧ p ⁻¹ᵁ X.basicOpen (d i) ≤ V (k i)) ∧
      ∀ t : X, (∃ O : X.Opens, t ∈ O ∧ IsIso (p ∣_ O)) ↔ ∃ i, t ∈ X.basicOpen (d i)

private lemma disc_shrink_iso (p : M ⟶ X) {D W : X.Opens} (h : D ≤ W)
    [IsIso (p ∣_ W)] : IsIso (p ∣_ D) := by
  have hp : p ⁻¹ᵁ D ≤ p ⁻¹ᵁ W := fun _ ha => h ha
  have sq : IsPullback (p ∣_ D) (M.homOfLE hp) (X.homOfLE h) (p ∣_ W) := by
    refine .of_bot ?_ ?_ (isPullback_morphismRestrict p W)
    · rw [M.homOfLE_ι, X.homOfLE_ι]
      exact isPullback_morphismRestrict p D
    · simp [← cancel_mono W.ι]
  exact sq.isIso_fst_of_isIso

private lemma disc_principal_at (p : M ⟶ X) (U : X.Opens) (hU : IsAffineOpen U)
    {ι : Type*} (V : ι → M.Opens) (hv : ∀ m, ∃ j, m ∈ V j)
    (t : X) (ht : t ∈ U) (W : X.Opens) (hw : t ∈ W) [IsIso (p ∣_ W)] :
    ∃ (k : ι) (d : Γ(X, U)), t ∈ X.basicOpen d ∧ IsIso (p ∣_ X.basicOpen d) ∧
      p ⁻¹ᵁ X.basicOpen d ≤ V k := by
  let F := inv (p ∣_ W) ≫ (p ⁻¹ᵁ W).ι
  obtain ⟨k, hk⟩ := hv (F ⟨t, hw⟩)
  let B := F ⁻¹ᵁ V k
  have hB : t ∈ W.ι ''ᵁ B := (W.mem_ι_image_iff (x := ⟨t, hw⟩)).mpr hk
  obtain ⟨d, hd, htd⟩ := hU.exists_basicOpen_le ⟨t, hB⟩ ht
  have hle := hd.trans (W.ι_image_le B)
  refine ⟨k, d, htd, disc_shrink_iso p hle, ?_⟩
  intro m hm
  let y : p ⁻¹ᵁ W := ⟨m, hle hm⟩
  have hy : ((p ∣_ W) y).val ∈ W.ι ''ᵁ B := by
    rw [morphismRestrict_base_coe p W y]
    exact hd hm
  have he : F ((p ∣_ W) y) = m := by
    change ((p ∣_ W) ≫ F) y = m
    unfold F
    rw [IsIso.hom_inv_id_assoc]
    rfl
  rw [← he]
  exact W.mem_ι_image_iff.mp hy

/-- Apply quasi-compactness to precisely the isomorphism locus.
Each selected open retains its source chart and model chart. -/
theorem native_disc_principal [TopologicalSpace.NoetherianSpace X] (p : M ⟶ X) :
    nativeDiscPrincipalContract p := by
  classical
  intro β U hU hu ι V hv
  let S : Set X := {t | ∃ O : X.Opens, t ∈ O ∧ IsIso (p ∣_ O)}
  have h (t : S) : ∃ (a : β) (k : ι) (d : Γ(X, U a)),
      t.val ∈ X.basicOpen d ∧ IsIso (p ∣_ X.basicOpen d) ∧ p ⁻¹ᵁ X.basicOpen d ≤ V k := by
    obtain ⟨W, hw, hi⟩ := t.property
    obtain ⟨a, ha⟩ := hu t.val
    exact ⟨a, disc_principal_at p (U a) (hU a) V hv t.val ha W hw⟩
  choose a k d hd using h
  obtain ⟨s, hs⟩ := (TopologicalSpace.NoetherianSpace.isCompact S).elim_finite_subcover
    (fun t : S => (X.basicOpen (d t) : Set X)) (fun t => (X.basicOpen (d t)).isOpen)
    (fun t ht => Set.mem_iUnion.mpr ⟨⟨t, ht⟩, (hd ⟨t, ht⟩).1⟩)
  refine ⟨↥s, inferInstance, fun i => a i.val, fun i => k i.val, fun i => d i.val,
    fun i => (hd i.val).2, fun t => ⟨?_, ?_⟩⟩
  · intro ht
    obtain ⟨i, hi, ht'⟩ := Set.mem_iUnion₂.mp (hs ht)
    exact ⟨⟨i, hi⟩, ht'⟩
  · rintro ⟨i, hi⟩
    exact ⟨_, hi, (hd i.val).2.1⟩

end DifferentialGeometry.PDE.RicciFlow
end
