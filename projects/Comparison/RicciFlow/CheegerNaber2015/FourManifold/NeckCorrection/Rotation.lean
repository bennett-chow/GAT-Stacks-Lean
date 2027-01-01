/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckCorrection.Deck
import RicciFlow.CheegerNaber2015.FourManifold.SpaceForm.QuotientIsometry

/-! Descent of the specific orthogonal alignment to the two actual quotient cylinders. -/
noncomputable section
open Set Metric Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "S" => sphere (0 : E) 1
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩

/-- The aligning orthogonal map itself gives a radius-preserving smooth change of quotient
cylinder, and its angular factor is an isometry for the round quotient metrics. -/
theorem IsAlignedShellTransition.exists_rotation_descent
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {Q D : RoundSphereQuotient E 3}
    {e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞}
    {e' : PartialDiffeomorph J (𝓡 4) (positiveRadius × D.Q) M ∞}
    {l r η ε : ℝ} {K : Set E} {A : E ≃ₗᵢ[ℝ] E} {F : E → E}
    (H : IsAlignedShellTransition Q D e e' l r K η ε A F) (hc : Nat.card Q.Γ = Nat.card D.Γ) :
    ∃ (f : Q.Q ≃ₘ⟮𝓡 3,𝓡 3⟯ D.Q) (B : (positiveRadius × Q.Q) ≃ₘ⟮J,J⟯ (positiveRadius × D.Q)),
      Diffeomorph.pullbackMetricCross D.gQuot f = Q.gQuot ∧
      (∀ z, B z = (z.1,f z.2)) ∧ ∀ x : E, x ≠ 0 →
        B (roundShellCover Q x) = roundShellCover D (A x) := by
  obtain ⟨σ,hσ⟩ := H.exists_deck_equivalence hc
  have hγ (γ : Q.Γ) : MulAut.conj A (Q.ρ γ) = D.ρ (σ γ) := by
    apply LinearIsometryEquiv.ext
    intro y
    change A (Q.ρ γ (A.symm y)) = D.ρ (σ γ) y
    rw [hσ,A.apply_symm_apply]
  have hconj : Q.ρ.range.map (MulAut.conj A).toMonoidHom = D.ρ.range := by
    ext T
    constructor
    · rintro ⟨_,⟨γ,rfl⟩,rfl⟩
      exact ⟨σ γ,(hγ γ).symm⟩
    · rintro ⟨δ,rfl⟩
      obtain ⟨γ,rfl⟩ := σ.surjective δ
      exact ⟨Q.ρ γ,⟨γ,rfl⟩,hγ γ⟩
  obtain ⟨f,hf,hp⟩ := exists_round_isometry_of_conjugate Q D A hconj
  let B := (Diffeomorph.refl 𝓘(ℝ) positiveRadius ∞).prodCongr f
  refine ⟨f,B,hf,fun _ => rfl,?_⟩
  intro x hx
  let P := roundPolarFour (Diffeomorph.refl (𝓡 3) S ∞)
  obtain ⟨⟨t,u⟩,he⟩ := P.surjective (⟨x,hx⟩ : puncturedFourSpace)
  have h : t.val • u.val = x := congrArg Subtype.val he
  have ht : A (t.val • u.val) = t.val • (sphereDiffeo (n := 3) A u).val := A.map_smul _ _
  rw [← h,ht,roundShellCover_smul_of_direction,roundShellCover_smul_of_direction]
  exact Prod.ext rfl (hp u)

end DifferentialGeometry.FourManifold
