/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.SpaceForm.Intertwiner
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! # Finite orthogonal representation models for a prescribed finite group -/

noncomputable section
open Set Metric Finset
namespace DifferentialGeometry.FourManifold
variable {E Γ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group Γ] [Finite Γ]

/-- A finite family of actual orthogonal representations exhausts every representation in
a prescribed class up to invertible intertwining. In particular the representatives of
free actions may all be chosen free. -/
theorem exists_finite_orthogonal_action_models (classOf : Set (Γ →* E ≃ₗᵢ[ℝ] E)) :
    ∃ models : Finset (Γ →* E ≃ₗᵢ[ℝ] E), (↑models : Set _) ⊆ classOf ∧
      ∀ ρ ∈ classOf, ∃ σ ∈ models, ∃ A : E ≃L[ℝ] E, ∀ γ v, A (ρ γ v) = σ γ (A v) := by
  classical
  let : Fintype Γ := Fintype.ofFinite Γ
  let encode (ρ : Γ →* E ≃ₗᵢ[ℝ] E) (γ : Γ) := (ρ γ).toContinuousLinearEquiv.toContinuousLinearMap
  let K := encode '' classOf
  have hbound : K ⊆ closedBall (0 : Γ → E →L[ℝ] E) 1 := by
    rintro _ ⟨ρ,_,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro γ
    exact (ρ γ).toLinearIsometry.norm_toContinuousLinearMap_le
  have hc : IsCompact (closure K) := (isBounded_closedBall.subset hbound).isCompact_closure
  obtain ⟨T,hTK,hT,hcov⟩ := exists_finite_cover_balls_of_isCompact_closure hc
    (by norm_num : (0:ℝ) < 1/2)
  let ρ₀ (t : T) := Classical.choose (hTK t.property)
  have h₀ (t : T) : ρ₀ t ∈ classOf ∧ encode (ρ₀ t) = t.val :=
    Classical.choose_spec (hTK t.property)
  let : Fintype T := hT.fintype
  refine ⟨univ.image ρ₀,?_,?_⟩
  · intro ρ hρ
    obtain ⟨t,_,rfl⟩ := mem_image.mp hρ
    exact (h₀ t).1
  · intro ρ hρ
    obtain ⟨t,ht,hd⟩ := mem_iUnion₂.mp (hcov (mem_image_of_mem encode hρ))
    let u : T := ⟨t,ht⟩
    refine ⟨ρ₀ u,mem_image_of_mem _ (mem_univ _),exists_linear_intertwiner_of_close _ _ ?_⟩
    intro γ
    change ‖encode ρ γ - encode (ρ₀ u) γ‖ ≤ _
    rw [← dist_eq_norm,(h₀ u).2]
    exact (dist_le_pi_dist (encode ρ) t γ).trans (mem_ball.mp hd).le

end DifferentialGeometry.FourManifold
