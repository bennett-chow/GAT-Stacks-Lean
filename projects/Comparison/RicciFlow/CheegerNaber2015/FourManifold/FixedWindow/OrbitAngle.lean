import RicciFlow.CheegerNaber2015.FourManifold.FlatAnnulus.EuclideanBalls
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Opposite radial directions exclude every nontrivial free orthogonal quotient -/
noncomputable section
open Set Metric
open scoped RealInnerProductSpace
namespace DifferentialGeometry.FourManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (Γ : Subgroup (E ≃ₗᵢ[ℝ] E)) [Fintype Γ]
  (hfree : ∀ A : Γ, A ≠ 1 → ∀ x : E, A.val x = x → x = 0)

include hfree in
/-- In a nontrivial free finite orthogonal quotient every pair of directions makes an
angle at most π/2. This squared-distance form also applies to unequal radii. -/
theorem orbit_dist_sq_le_sum_sq_of_nontrivial [Nontrivial Γ] (x y : euclideanOrbitSpace Γ) :
    dist x y ^ 2 ≤ dist x (orbitProjection Γ 0) ^ 2 + dist y (orbitProjection Γ 0) ^ 2 := by
  classical
  obtain ⟨u,rfl⟩ := orbitProjection_surjective Γ x
  obtain ⟨v,rfl⟩ := orbitProjection_surjective Γ y
  obtain ⟨B,hB⟩ := exists_ne (1:Γ)
  have hfix : B.val (∑ A : Γ, A.val v) = ∑ A : Γ, A.val v := by
    rw [map_sum]
    exact Equiv.sum_comp (Equiv.mulLeft B) (fun A : Γ => A.val v)
  have hz := hfree B hB _ hfix
  have hsum : ∑ A : Γ, ⟪u, A.val v⟫ = 0 := by rw [← inner_sum, hz, inner_zero_right]
  have hex : ∃ A : Γ, 0 ≤ ⟪u, A.val v⟫ := by
    by_contra! h
    exact (Finset.sum_neg (fun A _ => h A) Finset.univ_nonempty).ne hsum
  obtain ⟨A,hA⟩ := hex
  have hdist := dist_orbitProjection_le Γ u (A.val v)
  rw [orbitProjection_map] at hdist
  apply (pow_le_pow_left₀ dist_nonneg hdist 2).trans
  rw [dist_to_orbit_origin, dist_to_orbit_origin, dist_eq_norm, norm_sub_sq_real, A.val.norm_map]
  linarith

/-- The orbit projection induces a based isometry when the action group is trivial. -/
def trivialOrbitIsometry [Subsingleton Γ] : E ≃ᵢ euclideanOrbitSpace Γ := by
  have hiso : Isometry (orbitProjection Γ) := Isometry.of_dist_eq fun x y => by
    obtain ⟨A,h⟩ := exists_dist_orbitProjection_eq Γ x y
    simpa [Subsingleton.elim A 1] using h
  exact ⟨Equiv.ofBijective _ ⟨hiso.injective, orbitProjection_surjective Γ⟩, hiso⟩

@[simp] theorem trivialOrbitIsometry_apply [Subsingleton Γ] (v : E) :
    trivialOrbitIsometry Γ v = orbitProjection Γ v := rfl

end DifferentialGeometry.FourManifold
