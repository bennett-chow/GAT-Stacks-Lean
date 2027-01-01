/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.SpaceForm.BoundedGroups
import RicciFlow.CheegerNaber2015.FourManifold.SpaceForm.QuotientIsometry

/-! # Finitely many isometry types of positively volumed three-dimensional spherical links -/

noncomputable section
open Set Function Manifold Metric MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Integral.Measure
universe u
local notation "V₄" => EuclideanSpace ℝ (Fin 4)
local notation "O₄" => V₄ ≃ₗᵢ[ℝ] V₄
private local instance : Fact (Module.finrank ℝ V₄ = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

private theorem conjugate_of_common_model {G H J : Subgroup O₄} {A B : O₄}
    (h₁ : G.map (MulAut.conj A).toMonoidHom = J) (h₂ : H.map (MulAut.conj B).toMonoidHom = J) :
    G.map (MulAut.conj (B⁻¹*A)).toMonoidHom = H := by
  ext T
  constructor
  · rintro ⟨X,hX,rfl⟩
    have hx : MulAut.conj A X ∈ J := h₁ ▸ ⟨X,hX,rfl⟩
    rw [← h₂] at hx
    obtain ⟨Y,hY,he⟩ := hx
    change B*Y*B⁻¹ = A*X*A⁻¹ at he
    have ht : (B⁻¹*A)*X*(B⁻¹*A)⁻¹ = Y := calc
      _ = B⁻¹*(A*X*A⁻¹)*B := by group
      _ = Y := by rw [← he]; group
    change (B⁻¹*A)*X*(B⁻¹*A)⁻¹ ∈ H
    rwa [ht]
  · intro hT
    have hx : MulAut.conj B T ∈ J := h₂ ▸ ⟨T,hT,rfl⟩
    rw [← h₁] at hx
    obtain ⟨X,hX,he⟩ := hx
    refine ⟨X,hX,?_⟩
    change A*X*A⁻¹ = B*T*B⁻¹ at he
    change (B⁻¹*A)*X*(B⁻¹*A)⁻¹ = T
    calc
      _ = B⁻¹*(A*X*A⁻¹)*B := by group
      _ = T := by rw [he]; group

/-- There are only finitely many round three-dimensional quotient metrics of volume ≥ v,
up to isometric diffeomorphism. Every listed model is itself a smooth round quotient of
volume ≥ v. This proves finiteness for the link models used in the Section 8 necks. -/
theorem exists_finite_round_link_metrics {v : ℝ} (hv : 0 < v) :
    ∃ models : Finset (RoundSphereQuotient.{0,u} V₄ 3),
      (∀ D ∈ models, v ≤ (riemannianVolumeMeasure (𝓡 3) D.Q D.gQuot).real univ) ∧
      ∀ D : RoundSphereQuotient.{0,u} V₄ 3,
        v ≤ (riemannianVolumeMeasure (𝓡 3) D.Q D.gQuot).real univ →
        ∃ F ∈ models, ∃ f : D.Q ≃ₘ⟮𝓡 3, 𝓡 3⟯ F.Q,
          Diffeomorph.pullbackMetricCross F.gQuot f = D.gQuot := by
  classical
  obtain ⟨N,hN⟩ := exists_order_bound_of_link_volume (E := V₄) (n := 3) hv
  obtain ⟨T,_,hT⟩ := exists_finite_orthogonal_subgroup_models (ι := Fin 4) N
  let Good (D : RoundSphereQuotient.{0,u} V₄ 3) :=
    v ≤ (riemannianVolumeMeasure (𝓡 3) D.Q D.gQuot).real univ
  let Realized (H : Subgroup O₄) := ∃ D : RoundSphereQuotient.{0,u} V₄ 3, Good D ∧
    ∃ U : O₄, D.ρ.range.map (MulAut.conj U).toMonoidHom = H
  let I := T.filter Realized
  have hI (i : I) : Realized i.val := (Finset.mem_filter.mp i.property).2
  let model (i : I) := Classical.choose (hI i)
  have hmodel (i : I) : Good (model i) ∧ ∃ U : O₄,
      (model i).ρ.range.map (MulAut.conj U).toMonoidHom = i.val := Classical.choose_spec (hI i)
  refine ⟨Finset.univ.image model,?_,?_⟩
  · intro F hF
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hF
    exact (hmodel i).1
  · intro D hD
    let : Finite D.ρ.range := Finite.of_surjective _ D.ρ.rangeRestrict_surjective
    have hρ : Nat.card D.ρ.range ≤ N := (Nat.card_le_card_of_surjective _
      D.ρ.rangeRestrict_surjective).trans (hN D hD)
    obtain ⟨H,hH,U,hU⟩ := hT D.ρ.range hρ
    let i : I := ⟨H,Finset.mem_filter.mpr ⟨hH,D,hD,U,hU⟩⟩
    obtain ⟨V,hV⟩ := (hmodel i).2
    obtain ⟨f,hf,_⟩ := exists_round_isometry_of_conjugate D (model i) (V⁻¹*U)
      (conjugate_of_common_model hU hV)
    exact ⟨model i,Finset.mem_image_of_mem _ (Finset.mem_univ _),f,hf⟩

end DifferentialGeometry.FourManifold
