/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckLabels.Orthogonal
import RicciFlow.CheegerNaber2015.FourManifold.SpaceForm.QuotientIsometry

/-! A pointed metric quotient determines the orthogonal deck group up to conjugacy. -/
noncomputable section
open Set Metric Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry
local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "S" => sphere (0 : E) 1
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩

private theorem conjugation_mem_of_lift (Q D : RoundSphereQuotient E 3) (U : E ≃ₗᵢ[ℝ] E)
    (f : Q.Q → D.Q) (hf : ∀ x : S, D.proj (sphereDiffeo (n := 3) U x) = f (Q.proj x))
    (γ : Q.Γ) : MulAut.conj U (Q.ρ γ) ∈ D.ρ.range := by
  obtain ⟨δ,hδ⟩ := round_lift_deck_action Q D (sphereDiffeo (n := 3) U).continuous hf γ
  have h (x : E) : U (Q.ρ γ x) = D.ρ δ (U x) := by
    by_cases hx : x = 0
    · simp [hx]
    let z : S := ⟨‖x‖⁻¹ • x,by rw [mem_sphere_zero_iff_norm,norm_smul]; simp [hx]⟩
    have he := congrArg Subtype.val (hδ z)
    change U (Q.ρ γ (‖x‖⁻¹ • x)) = D.ρ δ (U (‖x‖⁻¹ • x)) at he
    simp only [map_smul] at he
    exact (smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.mpr hx))) he
  refine ⟨δ,?_⟩
  apply LinearIsometryEquiv.ext
  intro x
  change D.ρ δ x = U (Q.ρ γ (U.symm x))
  rw [h,U.apply_symm_apply]

/-- A based isometry of Euclidean quotient cones recovers conjugacy in O(4) of the actual
representations, and hence a smooth isometry of the original round quotient links. -/
theorem HasMarkedQuotientIsometry.exists_conjugacy {Q D : RoundSphereQuotient E 3}
    (H : HasMarkedQuotientIsometry Q D) :
    ∃ U : E ≃ₗᵢ[ℝ] E, Q.ρ.range.map (MulAut.conj U).toMonoidHom = D.ρ.range ∧
      ∃ f : Q.Q ≃ₘ⟮𝓡 3, 𝓡 3⟯ D.Q, Diffeomorph.pullbackMetricCross D.gQuot f = Q.gQuot ∧
        ∀ x : S, f (Q.proj x) = D.proj (sphereDiffeo (n := 3) U x) := by
  obtain ⟨f,U,hU⟩ := H.exists_orthogonal_lift
  have hs (x : S) : Q.proj (sphereDiffeo (n := 3) U.symm x) = f.symm (D.proj x) := by
    apply f.injective
    rw [f.apply_symm_apply,← hU]
    exact congrArg D.proj (Subtype.ext (U.apply_symm_apply x.val))
  have hconj : Q.ρ.range.map (MulAut.conj U).toMonoidHom = D.ρ.range := by
    ext T
    constructor
    · rintro ⟨_,⟨γ,rfl⟩,rfl⟩
      exact conjugation_mem_of_lift Q D U f hU γ
    · rintro ⟨δ,rfl⟩
      have h := conjugation_mem_of_lift D Q U.symm f.symm hs δ
      refine ⟨MulAut.conj U.symm (D.ρ δ),h,?_⟩
      change U*(U⁻¹*(D.ρ δ)*(U⁻¹)⁻¹)*U⁻¹ = D.ρ δ
      group
  exact ⟨U,hconj,exists_round_isometry_of_conjugate Q D U hconj⟩

end DifferentialGeometry.FourManifold
