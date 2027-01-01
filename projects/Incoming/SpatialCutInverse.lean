/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialRowProduct

/-! # Inverse rows on the prescribed open -/

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open DifferentialGeometry.PDE.RicciFlow Filter
open scoped Topology ContDiff

namespace MMPCheck.Projective

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Multiply every inverse row by each deletion equation. Membership
is computed on the prime spectrum. In every pair of affine patches
the extra factor is independent of the model coordinate. -/
theorem spatial_cut_inverse : SpatialCutInverse 𝒜 := by
  intro τ B _ _ _ ℬ _ β ι _ _ v hv w hw ha hb M X _ p i _ j V hV
  obtain ⟨L, hl, N, hn, g, hg, he, hw'⟩ :=
    native_disc_inverse_value 𝒜 ℬ v hv w hw ha hb p i j
  obtain ⟨R, hR, D, hd, r, hr, ho⟩ := open_equations 𝒜 v hv ha i V
  let f := fun u : R × L => fun k => r u.1 () * g u.2 k
  have hf (u : R × L) (k) : f u k ∈ 𝒜 (D + N) :=
    SetLike.mul_mem_graded (hr u.1 ()) (hg u.2 k)
  refine ⟨R × L, inferInstance, D + N, Nat.add_pos_left hd _, f, hf, ?_, ?_⟩
  · intro t
    constructor
    · intro ht
      obtain ⟨a, _, ha'⟩ := (ho t).mp ht
      obtain ⟨b, k, hb'⟩ := (he t).mp (hV t ht)
      refine ⟨(a, b), k, ?_⟩
      dsimp only [f]
      rw [Proj.basicOpen_mul]
      exact ⟨ha', hb'⟩
    rintro ⟨u, k, hu⟩
    dsimp only [f] at hu
    rw [Proj.basicOpen_mul] at hu
    exact (ho t).mpr ⟨u.1, (), hu.1⟩
  intro m ε _ b h k h' F W
  obtain ⟨_, h₁, h₂⟩ := hw' m ε b h k h'
  refine ⟨h₁, ?_⟩
  intro u l
  dsimp only [F]
  rw [spatial_row_product 𝒜 (p ≫ i) m ε (hv b) h (hr u.1 ()) (hg u.2 l) (hf u l),
      spatial_row_product 𝒜 (p ≫ i) m ε (hv b) h (hr u.1 ()) (hg u.2 k) (hf u k),
      mul_assoc]
  exact congrArg (nativeDiscProjValue 𝒜 (p ≫ i) m ε (hv b) h (hr u.1 ()) * ·) (h₂ u.2 l)


end MMPCheck.Projective
end
