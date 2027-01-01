/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGlobalRow
import OriginalDiscHomogeneousSources

/-! # Homogeneous inverse rows with support and direction -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Homogeneous inverse rows of one common positive degree on
the original base embedding. Detect the entire isomorphism locus
and retain the direction in the given map to the model Proj. -/
def nativeDiscGlobalInverseContract : Prop :=
  ∀ {τ : Type*} {B : Type u} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    (ℬ : ℕ → τ) [GradedRing ℬ] {β ι : Type*} [Fintype ι]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1) (w : ι → B) (hw : ∀ j, w j ∈ ℬ 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ → Algebra.adjoin (ℬ 0) (Set.range w) = ⊤ →
    ∀ {M X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
      (p : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] (j : M ⟶ Proj ℬ),
      let U := fun b => i ⁻¹ᵁ Proj.basicOpen 𝒜 (v b)
      let V := fun k => j ⁻¹ᵁ Proj.basicOpen ℬ (w k)
      let z := fun k l => j.app (Proj.basicOpen ℬ (w k))
        (Proj.awayToSection ℬ (w k) (Away.isLocalizationElem (hw k) (hw l)))
      ∃ (L : Type u) (_ : Fintype L) (a : L → β) (k : L → ι) (d : ∀ r, Γ(X, U (a r)))
        (h : ∀ r, p ⁻¹ᵁ X.basicOpen (d r) ≤ V (k r))
        (N : ℕ) (_ : 0 < N) (g : L → ι → A) (hg : ∀ r l, g r l ∈ 𝒜 N),
        (∀ t : X, (∃ O : X.Opens, t ∈ O ∧ IsIso (p ∣_ O)) ↔
          ∃ r l, t ∈ i ⁻¹ᵁ Proj.basicOpen 𝒜 (g r l)) ∧
        ∀ r, IsIso (p ∣_ X.basicOpen (d r)) ∧
          i ⁻¹ᵁ Proj.basicOpen 𝒜 (g r (k r)) = X.basicOpen (d r) ∧
          (∀ l, i ⁻¹ᵁ Proj.basicOpen 𝒜 (g r l) ≤ X.basicOpen (d r)) ∧
          let c := fun l => i.app (Proj.basicOpen 𝒜 (v (a r)))
            (Proj.awayToSection 𝒜 (v (a r)) (Away.isLocalizationElem (hv (a r)) (hg r l)))
          let row := fun l => p.app (X.basicOpen (d r))
            (algebraMap Γ(X, U (a r)) Γ(X, X.basicOpen (d r)) (c l))
          IsUnit (row (k r)) ∧
            ∀ l, row l = row (k r) * M.presheaf.map (homOfLE (h r)).op (z (k r) l)

open private pulled_cover from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGraphImmersion

/-- The same homogeneous family detects the isomorphism locus
and pulls back on each piece to a unit times the given model row. -/
theorem native_disc_global_inverse : nativeDiscGlobalInverseContract 𝒜 := by
  intro τ B _ _ _ ℬ _ β ι _ v hv w hw ha hb M X _ p i _ j U V z
  have hu (b) : IsAffineOpen (U b) :=
    (Proj.isAffineOpen_basicOpen 𝒜 (v b) (hv b) Nat.one_pos).preimage i
  have hcov (t : X) : ∃ b, t ∈ U b := (native_disc_proj_cover 𝒜 v hv ha).1 (i t)
  have hz : nativeDiscCoordinateCover V z :=
    pulled_cover j _ _ (native_disc_proj_cover ℬ w hw hb)
  obtain ⟨L, hl, a, k, d, h, c, ho, hr⟩ := native_disc_finite_rows p U hu hcov V z hz
  obtain ⟨N, hN, g, hg, he⟩ := native_disc_homogeneous_rows 𝒜 i
    (fun r => v (a r)) (fun r => hv (a r)) c
  refine ⟨L, hl, a, k, d, h, N, hN, g, hg, ?_, ?_⟩
  · intro t
    rw [ho]
    exact exists_congr fun r => exists_congr fun l => by rw [(he r l).2.2]
  intro r
  obtain ⟨hi, hk, hm, hrow⟩ := hr r
  refine ⟨hi, (he r (k r)).2.2.trans hk, fun l => (he r l).2.2.trans_le (hm l), ?_⟩
  intro c' row
  have hc : c' = c r := funext fun l => (he r l).2.1
  unfold row
  rw [hc]
  exact hrow

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_global_inverse))

end DifferentialGeometry.PDE.RicciFlow
end
