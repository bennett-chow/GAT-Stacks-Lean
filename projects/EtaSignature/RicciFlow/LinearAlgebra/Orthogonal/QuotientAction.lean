/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import IndexTheory.Topology.SphericalCotangentDefect
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Orthogonal actions on effective quotients -/

namespace RicciFlow.OrthogonalAction

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1

variable {G : Type*} [Group G] (K : Subgroup G) [K.Normal]
  (ρ : G →* (E4 ≃ₗᵢ[ℝ] E4)) (hK : K ≤ ρ.ker)

/-- The canonical descended action preserves the original orientation. -/
theorem det_quotient_lift
    (hdet : ∀ g, LinearMap.det (ρ g).toLinearEquiv.toLinearMap = 1)
    (g : G ⧸ K) :
    LinearMap.det (QuotientGroup.lift K ρ hK g).toLinearEquiv.toLinearMap = 1 := by
  induction g using QuotientGroup.induction_on with
  | H g => exact hdet g

/-- Freeness of the canonical quotient is exactly the assertion that every raw
stabilizer lies in the specified kernel subgroup. -/
theorem quotient_lift_free_iff :
    (∀ g : G ⧸ K, ∀ x : S3, QuotientGroup.lift K ρ hK g (x : E4) = x → g = 1) ↔
      ∀ g : G, ∀ x : S3, ρ g (x : E4) = x → g ∈ K := by
  constructor
  · intro h g x hfix
    exact (QuotientGroup.eq_one_iff g).mp (h (QuotientGroup.mk g) x hfix)
  · intro h g
    induction g using QuotientGroup.induction_on with
    | H g =>
      intro x hfix
      exact (QuotientGroup.eq_one_iff g).mpr (h g x hfix)

/-- A representation free on the nonempty unit three-sphere is faithful. -/
theorem injective_of_free
    (hfree : ∀ g : G, ∀ x : S3, ρ g (x : E4) = x → g = 1) :
    Function.Injective ρ := by
  apply ρ.ker_eq_bot_iff.mp
  apply bot_unique
  intro g hg
  change g = 1
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : E4)) (r := 1)).mpr (by norm_num)
  apply hfree g ⟨x, hx⟩
  rw [show ρ g = 1 from hg]
  rfl

end RicciFlow.OrthogonalAction
