/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Algebra.Group.Hom.Defs

/-! # Sphere freeness under an intertwining linear isometry -/

namespace RicciFlow.OrthogonalAction

/-- An explicit isometric intertwiner transports sphere freeness in both directions. -/
theorem free_iff_of_intertwining {G H E : Type*} [Group G] [Group H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (σ : H →* (E ≃ₗᵢ[ℝ] E))
    (e : G ≃* H) (C : E ≃ₗᵢ[ℝ] E)
    (h : ∀ g, σ (e g) * C = C * ρ g) (r : ℝ) :
    (∀ g : G, ∀ x : Metric.sphere (0 : E) r, ρ g (x : E) = x → g = 1) ↔
      (∀ g : H, ∀ x : Metric.sphere (0 : E) r, σ g (x : E) = x → g = 1) := by
  have hc (x : E) : C x ∈ Metric.sphere (0 : E) r ↔ x ∈ Metric.sphere (0 : E) r := by
    simp only [Metric.mem_sphere, dist_zero_right, C.norm_map]
  constructor
  · intro hf g x hx
    apply e.symm.injective
    rw [map_one]
    apply hf (e.symm g) ⟨C.symm x, (hc _).mp (by rw [C.apply_symm_apply]; exact x.property)⟩
    apply C.injective
    have hi := congrArg (fun f : E ≃ₗᵢ[ℝ] E => f (C.symm x)) (h (e.symm g))
    change σ (e (e.symm g)) (C (C.symm x)) = C (ρ (e.symm g) (C.symm x)) at hi
    rw [e.apply_symm_apply, C.apply_symm_apply, hx] at hi
    simpa only [C.apply_symm_apply] using hi.symm
  · intro hf g x hx
    apply e.injective
    rw [map_one]
    apply hf (e g) ⟨C x, (hc _).mpr x.property⟩
    have hi := congrArg (fun f : E ≃ₗᵢ[ℝ] E => f x) (h g)
    change σ (e g) (C x) = C (ρ g x) at hi
    rw [hx] at hi
    exact hi

end RicciFlow.OrthogonalAction
