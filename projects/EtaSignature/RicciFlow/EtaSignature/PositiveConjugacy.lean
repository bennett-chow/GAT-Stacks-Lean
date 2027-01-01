/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.ActionEquivalence

/-! # Intrinsic defects under positive orthogonal conjugacy and group reparametrization -/

namespace IndexTheory.SphericalCotangentDefect

open scoped Matrix

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- An actual positive matrix conjugacy preserves the intrinsic defect.
Freeness and spectral conclusions are not hypotheses of this algebraic identity. -/
theorem cotangentDefect_eq_of_pos_conjugacy {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (ρ : G →* (E4 ≃ₗᵢ[ℝ] E4)) (σ : H →* (E4 ≃ₗᵢ[ℝ] E4))
    (e : G ≃* H) (P : Matrix (Fin 4) (Fin 4) ℝ)
    (hP : Pᵀ * P = 1) (hp : P.det = 1)
    (hmat : ∀ g, standardMatrix (ρ g).toLinearEquiv.toLinearMap =
      P * standardMatrix (σ (e g)).toLinearEquiv.toLinearMap * Pᵀ) :
    cotangentDefect ρ = cotangentDefect σ := by
  rw [← cotangentDefect_comp_equiv σ e]
  unfold cotangentDefect
  congr 2
  apply Finset.sum_congr rfl
  intro g _
  rw [hmat, rotationCotProduct_conj _ _ hP hp]
  rfl

end IndexTheory.SphericalCotangentDefect
