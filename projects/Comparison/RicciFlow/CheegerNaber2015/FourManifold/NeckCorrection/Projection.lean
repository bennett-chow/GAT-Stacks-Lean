/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.LiftedTransition.CoverLift
import RicciFlow.CheegerNaber2015.FourManifold.QuotientCone.OrbitRays

/-! Positive-radius shell coordinates recognize precisely the Euclidean deck orbits. -/
noncomputable section
open Set Metric Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "S" => sphere (0 : E) 1
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩

theorem quotientRay_roundShellCover (Q : RoundSphereQuotient E 3) [Fintype Q.ρ.range]
    {x : E} (hx : x ≠ 0) :
    quotientRay Q (roundShellCover Q x).1 (roundShellCover Q x).2 =
      orbitProjection Q.ρ.range x := by
  let P := roundPolarFour (Diffeomorph.refl (𝓡 3) S ∞)
  obtain ⟨⟨r,u⟩,he⟩ := P.surjective (⟨x,hx⟩ : puncturedFourSpace)
  have h : r.val • u.val = x := congrArg Subtype.val he
  rw [← h,roundShellCover_smul_of_direction,quotientRay_proj]

theorem roundShellCover_eq_iff_orbitProjection_eq (Q : RoundSphereQuotient E 3) [Fintype Q.ρ.range]
    {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    roundShellCover Q x = roundShellCover Q y ↔ orbitProjection Q.ρ.range x =
      orbitProjection Q.ρ.range y := by
  rw [← quotientRay_roundShellCover Q hx,← quotientRay_roundShellCover Q hy,quotientRay_eq_iff]
  exact Prod.ext_iff

theorem roundShellCover_deck (Q : RoundSphereQuotient E 3) (γ : Q.Γ) {x : E} (hx : x ≠ 0) :
    roundShellCover Q (Q.ρ γ x) = roundShellCover Q x := by
  let := deckFintype Q
  exact (roundShellCover_eq_iff_orbitProjection_eq Q (by simpa using hx) hx).mpr
    (orbitProjection_map Q.ρ.range ⟨Q.ρ γ,γ,rfl⟩ x)

end DifferentialGeometry.FourManifold
