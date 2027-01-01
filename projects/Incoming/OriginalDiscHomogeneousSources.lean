/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscHomogeneous
import OriginalDiscPrincipalSources

/-! # One positive degree for a finite family of affine rows -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- For a given closed immersion and a finite family of chart
rows, keep the prescribed chart sections and their entire nonzero
loci in a single degree, including away from each base chart. -/
def nativeDiscHomogeneousRowsContract : Prop :=
  ∀ {X : Scheme.{u}} (i : X ⟶ Proj 𝒜) [IsClosedImmersion i]
    {L ι : Type*} [Fintype L] [Fintype ι] (f : L → A) (hf : ∀ r, f r ∈ 𝒜 1)
    (c : ∀ r, ι → Γ(X, i ⁻¹ᵁ Proj.basicOpen 𝒜 (f r))),
    ∃ (N : ℕ) (_ : 0 < N) (g : L → ι → A) (hg : ∀ r j, g r j ∈ 𝒜 N),
      ∀ r j, f r ∣ g r j ∧
        i.app (Proj.basicOpen 𝒜 (f r))
          (Proj.awayToSection 𝒜 (f r) (Away.isLocalizationElem (hf r) (hg r j))) = c r j ∧
        i ⁻¹ᵁ Proj.basicOpen 𝒜 (g r j) = X.basicOpen (c r j)

/-- Lift each entry, then take one degree strictly larger
than all exponents before extending any of the entries. -/
theorem native_disc_homogeneous_rows : nativeDiscHomogeneousRowsContract 𝒜 := by
  classical
  intro X i _ L ι _ _ f hf c
  choose s hs using fun r j => i.app_surjective (Proj.basicOpen 𝒜 (f r))
    (Proj.isAffineOpen_basicOpen 𝒜 (f r) (hf r) Nat.one_pos) (c r j)
  choose n hn using fun r j => native_disc_homogeneous 𝒜 (f r) (hf r) (s r j)
  let K := Finset.univ.sup fun r => Finset.univ.sup (n r)
  have hlt (r j) : n r j < K + 1 := by
    apply Nat.lt_succ_of_le
    exact (Finset.le_sup (f := n r) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun t => Finset.univ.sup (n t)) (Finset.mem_univ r))
  choose g hg he using fun r j => hn r j (K + 1) (hlt r j)
  refine ⟨K + 1, Nat.succ_pos _, g, hg, ?_⟩
  intro r j
  obtain ⟨hd, hr, ho⟩ := he r j
  exact ⟨hd, by rw [hr, hs], by rw [ho, Scheme.preimage_basicOpen, hs]⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_homogeneous_rows))

end DifferentialGeometry.PDE.RicciFlow
end
