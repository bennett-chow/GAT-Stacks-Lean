/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Tactic.Linarith

/-!
# Energy identities for a differential and its formal adjoint

Let `d` and `δ` be actual linear operators on an inner-product space, formally
adjoint to each other, with `d ∘ d = 0`. Their ranges are orthogonal, the square
of `δ` vanishes, and the energy of `d + δ` is the sum of the two energies.
No boundedness, completeness, or finite-dimensionality is assumed.

On smooth inhomogeneous differential forms with the L² inner product, this is
the algebraic cancellation in the Gromov–Ruh blueprint's mixed-degree Hodge
estimate. Constructing the ordinary exterior differential, its geometric
codifferential, and their integration-by-parts identity remains separate.
-/

open scoped InnerProductSpace

namespace LinearMap.IsAdjointPair

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {d δ : E →ₗ[𝕜] E}

/-- The differential range and the formal-adjoint range are orthogonal. -/
theorem inner_map_adjoint_map_eq_zero
    (h : LinearMap.IsAdjointPair (innerₛₗ 𝕜 (E := E)).flip
      (innerₛₗ 𝕜 (E := E)).flip d δ)
    (hd : d.comp d = 0) (u v : E) : ⟪d u, δ v⟫_𝕜 = 0 := by
  have hdu : d (d u) = 0 := by
    simpa using congrArg (fun f : E →ₗ[𝕜] E => f u) hd
  apply inner_eq_zero_symm.mp
  simpa [hdu] using (h (d u) v).symm

/-- The formal adjoint of a differential also has square zero. -/
theorem adjoint_comp_self_eq_zero
    (h : LinearMap.IsAdjointPair (innerₛₗ 𝕜 (E := E)).flip
      (innerₛₗ 𝕜 (E := E)).flip d δ)
    (hd : d.comp d = 0) : δ.comp δ = 0 := by
  ext u
  apply ext_inner_right 𝕜
  intro v
  change ⟪δ (δ u), v⟫_𝕜 = ⟪(0 : E), v⟫_𝕜
  have hinner : ⟪δ u, d v⟫_𝕜 = ⟪δ (δ u), v⟫_𝕜 := h v (δ u)
  rw [inner_zero_left, ← hinner]
  exact inner_eq_zero_symm.mpr (h.inner_map_adjoint_map_eq_zero hd v u)

/-- Pythagoras for a differential image and an independently chosen adjoint image. -/
theorem norm_add_maps_sq_eq
    (h : LinearMap.IsAdjointPair (innerₛₗ 𝕜 (E := E)).flip
      (innerₛₗ 𝕜 (E := E)).flip d δ)
    (hd : d.comp d = 0) (u v : E) :
    ‖d u + δ v‖ ^ 2 = ‖d u‖ ^ 2 + ‖δ v‖ ^ 2 := by
  simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (h.inner_map_adjoint_map_eq_zero hd u v)

/-- The square of the Hodge–Dirac operator is the ordinary Hodge Laplacian. -/
theorem add_comp_self_eq
    (h : LinearMap.IsAdjointPair (innerₛₗ 𝕜 (E := E)).flip
      (innerₛₗ 𝕜 (E := E)).flip d δ)
    (hd : d.comp d = 0) : (d + δ).comp (d + δ) = d.comp δ + δ.comp d := by
  have hδ := h.adjoint_comp_self_eq_zero hd
  ext u
  have hdu : d (d u) = 0 := by
    simpa using congrArg (fun f : E →ₗ[𝕜] E => f u) hd
  have hδu : δ (δ u) = 0 := by
    simpa using congrArg (fun f : E →ₗ[𝕜] E => f u) hδ
  simp only [LinearMap.comp_apply, add_apply, map_add, hdu, hδu, zero_add, add_zero]
  exact add_comm _ _

/-- A vector is killed by the Hodge–Dirac operator exactly when it is closed and coclosed. -/
theorem ker_add_eq_inf
    (h : LinearMap.IsAdjointPair (innerₛₗ 𝕜 (E := E)).flip
      (innerₛₗ 𝕜 (E := E)).flip d δ)
    (hd : d.comp d = 0) : (d + δ).ker = d.ker ⊓ δ.ker := by
  ext u
  change d u + δ u = 0 ↔ d u = 0 ∧ δ u = 0
  constructor
  · intro hu
    have he := h.norm_add_maps_sq_eq hd u u
    rw [hu, norm_zero] at he
    have hdu : ‖d u‖ = 0 := by nlinarith [sq_nonneg ‖δ u‖]
    have hδu : ‖δ u‖ = 0 := by nlinarith [sq_nonneg ‖d u‖]
    exact ⟨norm_eq_zero.mp hdu, norm_eq_zero.mp hδu⟩
  · rintro ⟨hdu, hδu⟩
    rw [hdu, hδu, add_zero]

end LinearMap.IsAdjointPair
