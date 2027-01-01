/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Homotopy.Lifting

/-! # Actual homeomorphism lifts through a simply connected cover

The forward map and inverse are constructed as covering lifts with specified
basepoints. Uniqueness of lifts proves that they are mutual inverses.
-/

noncomputable section
namespace IsCoveringMap
variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
  [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → B}

/-- Every base homeomorphism lifts to a homeomorphism of a simply connected
cover, with any specified compatible source and target basepoints. -/
theorem exists_homeomorph_lift (hp : IsCoveringMap p) (d : B ≃ₜ B)
    (x₀ x₁ : E) (hstart : p x₁ = d (p x₀)) :
    ∃ F : E ≃ₜ E, F x₀ = x₁ ∧ ∀ x, p (F x) = d (p x) := by
  obtain ⟨F, hF, _⟩ := hp.existsUnique_continuousMap_lifts
    ⟨d ∘ p, d.continuous.comp hp.continuous⟩ x₀ x₁ hstart
  have hi : p x₀ = d.symm (p x₁) := by rw [hstart, d.symm_apply_apply]
  obtain ⟨G, hG, _⟩ := hp.existsUnique_continuousMap_lifts
    ⟨d.symm ∘ p, d.symm.continuous.comp hp.continuous⟩ x₁ x₀ hi
  have hFp (x : E) : p (F x) = d (p x) := congrFun hF.2 x
  have hGp (x : E) : p (G x) = d.symm (p x) := congrFun hG.2 x
  have hFG : (F : E → E) ∘ G = id := hp.eq_of_comp_eq
    (F.continuous.comp G.continuous) continuous_id (by
      funext x
      change p (F (G x)) = p x
      rw [hFp, hGp, d.apply_symm_apply]) x₁ (by
      change F (G x₁) = x₁
      rw [hG.1, hF.1])
  have hGF : (G : E → E) ∘ F = id := hp.eq_of_comp_eq
    (G.continuous.comp F.continuous) continuous_id (by
      funext x
      change p (G (F x)) = p x
      rw [hGp, hFp, d.symm_apply_apply]) x₀ (by
      change G (F x₀) = x₀
      rw [hF.1, hG.1])
  exact ⟨{
    toFun := F
    invFun := G
    left_inv := congrFun hGF
    right_inv := congrFun hFG
    continuous_toFun := F.continuous
    continuous_invFun := G.continuous }, hF.1, hFp⟩

end IsCoveringMap
