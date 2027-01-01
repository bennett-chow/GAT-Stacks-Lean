/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.RepresentationTheory.Invariants
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-! # Distances to an orbit of a finite orthogonal group

A finite linear action with no common nonzero fixed vector has zero
orbit barycenter. On the unit sphere every orbit meets the closed
hemisphere centered at any prescribed point. In Euclidean space the
same fact yields a quantitative improvement to a squared-distance bound.
-/
open Real
open scoped RealInnerProductSpace BigOperators
namespace BryantBlueprint.SphericalEnd
noncomputable section
variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (ρ : Representation ℝ G V)

/-- The orbit sum of a vector is fixed by every group element. -/
theorem finite_orbit_sum_fixed [Fintype G] (y : V) (g : G) :
    ρ g (∑ γ, ρ γ y) = ∑ γ, ρ γ y := by
  rw [map_sum]
  simp only [← Module.End.mul_apply, ← map_mul]
  exact Function.Bijective.sum_comp (Group.mulLeft_bijective g) (fun γ => ρ γ y)

/-- Some translate has inner product at least both zero and the
identity-translate inner product, when the only invariant vector is zero. -/
theorem exists_orbit_inner_ge_positivePart [Finite G]
    (hfixed : ∀ v : V, (∀ g, ρ g v = v) → v = 0) (x y : V) :
    ∃ g : G, max 0 ⟪x, y⟫ ≤ ⟪x, ρ g y⟫ := by
  let := Fintype.ofFinite G
  by_cases h : 0 ≤ ⟪x, y⟫
  · exact ⟨1, by simp [h]⟩
  have hsum : ∑ γ, ρ γ y = 0 := hfixed _ (finite_orbit_sum_fixed ρ y)
  have hs' : (∑ γ, ⟪x, ρ γ y⟫) = 0 := by rw [← inner_sum, hsum, inner_zero_right]
  rw [max_eq_left (le_of_not_ge h)]
  by_contra! hneg
  have hn := Finset.sum_neg (s := Finset.univ) (fun γ _ => hneg γ) Finset.univ_nonempty
  exact (ne_of_lt hn) hs'

/-- For a nontrivial finite linear action free off zero, the angular
distance to an arbitrary orbit is at most a right angle. In particular,
the unit round spherical space form has diameter at most `π/2`. -/
theorem exists_orbit_angle_le_right [Finite G] [Nontrivial G]
    (hfree : ∀ g : G, g ≠ 1 → ∀ v : V, ρ g v = v → v = 0) (x y : V) :
    ∃ g : G, InnerProductGeometry.angle x (ρ g y) ≤ π / 2 := by
  obtain ⟨g₀, h₀⟩ := exists_ne (1 : G)
  obtain ⟨g, hg⟩ := exists_orbit_inner_ge_positivePart ρ
    (fun v hv => hfree g₀ h₀ v (hv g₀)) x y
  exact ⟨g, Real.arccos_le_pi_div_two.mpr
    (div_nonneg ((le_max_left ..).trans hg) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))⟩

/-- Quantitative chordal estimate for a finite orthogonal action on its
moving subspace. The positive part is kept before integration. -/
theorem exists_orbit_sq_distance_le [Finite G]
    (hi : ∀ (g : G) (v : V), ‖ρ g v‖ = ‖v‖)
    (hfixed : ∀ v : V, (∀ g, ρ g v = v) → v = 0) (x y : V) :
    ∃ g : G, dist x (ρ g y) ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * max 0 ⟪x, y⟫ := by
  obtain ⟨g, hg⟩ := exists_orbit_inner_ge_positivePart ρ hfixed x y
  refine ⟨g, ?_⟩
  rw [dist_eq_norm, norm_sub_sq_real, hi]
  linarith

end
end BryantBlueprint.SphericalEnd
