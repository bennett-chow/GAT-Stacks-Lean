/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjSpan
import OriginalDiscGraphImmersionSources

/-! # Generating sections on the standard projective charts -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Actual sections over each standard affine open are generated
as a ring by the degree-zero coefficients and the coordinate ratios. -/
def nativeDiscProjSectionsContract : Prop :=
  ∀ {ι : Type*} [Fintype ι] (v : ι → A) (h : ∀ i, v i ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ i, IsAffineOpen (Proj.basicOpen 𝒜 (v i)) ∧
      ∀ T : Subring Γ(Proj 𝒜, Proj.basicOpen 𝒜 (v i)),
        (∀ r : 𝒜 0, Proj.awayToSection 𝒜 (v i) (algebraMap (𝒜 0) (Away 𝒜 (v i)) r) ∈ T) →
        (∀ j, Proj.awayToSection 𝒜 (v i) (Away.isLocalizationElem (h i) (h j)) ∈ T) →
        ∀ y, y ∈ T

/-- Use the canonical affine isomorphism on each chart, including
the zero localization when the standard open is empty. -/
theorem native_disc_proj_sections : nativeDiscProjSectionsContract 𝒜 := by
  intro ι _ v h hv i
  refine ⟨Proj.isAffineOpen_basicOpen 𝒜 (v i) (h i) Nat.one_pos, ?_⟩
  intro T hr hz y
  obtain ⟨x, rfl⟩ :=
    (Proj.basicOpenIsoAway 𝒜 (v i) (h i) Nat.one_pos).commRingCatIsoToRingEquiv.surjective y
  have hx : x ∈ Algebra.adjoin (𝒜 0)
      (Set.range fun j => Away.isLocalizationElem (h i) (h j)) := by
    rw [native_disc_proj_span 𝒜 v h hv i]
    exact Algebra.mem_top
  change Proj.awayToSection 𝒜 (v i) x ∈ T
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact hz j
  | algebraMap r => exact hr r
  | add x y _ _ hx hy => rw [map_add]; exact T.add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact T.mul_mem hx hy

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_proj_sections))

end DifferentialGeometry.PDE.RicciFlow
end
