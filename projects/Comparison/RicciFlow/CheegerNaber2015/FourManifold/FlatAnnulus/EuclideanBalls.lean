/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.FlatAnnulus.OrbitMetric

/-! # Exact Euclidean balls in the flat quotient away from the vertex, equation (8.10) -/

noncomputable section
open Metric Set
namespace DifferentialGeometry.FourManifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (Γ : Subgroup (E ≃ₗᵢ[ℝ] E)) [Fintype Γ]
variable (hfree : ∀ A : Γ, A ≠ 1 → ∀ x : E, A.val x = x → x = 0)

include hfree in
/-- Orthogonal quotient projection preserves all pairwise distances in the whole closed
ball as long as four radii fit inside the uniform orbit displacement bound. -/
theorem dist_orbitProjection_eq_on_closedBall {x y z : E} {r : ℝ}
    (hr : 4 * r * (Fintype.card Γ : ℝ) ≤ ‖x‖) (hy : y ∈ closedBall x r) (hz : z ∈ closedBall x r) :
    dist (orbitProjection Γ y) (orbitProjection Γ z) = dist y z := by
  apply le_antisymm (dist_orbitProjection_le Γ y z)
  obtain ⟨A,hA⟩ := exists_dist_orbitProjection_eq Γ y z
  rw [hA]
  by_cases he : A = 1
  · subst A
    exact le_rfl
  have hN : 0 < (Fintype.card Γ : ℝ) := by exact_mod_cast Fintype.card_pos
  have h := hr.trans (norm_le_group_order_mul_displacement Γ hfree A he x)
  rw [mul_comm (4*r)] at h
  have hsep := le_of_mul_le_mul_left h hN
  have htri := dist_triangle4 x y (A.val z) (A.val x)
  rw [A.val.dist_map,dist_comm x y] at htri
  have hy' : dist y x ≤ r := hy
  have hz' : dist z x ≤ r := hz
  have hh := dist_triangle y x z
  rw [dist_comm x z] at hh
  linarith

/-- Every quotient ball has a nearest lift at every center, without a freeness assumption. -/
theorem image_closedBall_orbitProjection (x : E) (r : ℝ) :
    orbitProjection Γ '' closedBall x r = closedBall (orbitProjection Γ x) r := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (dist_orbitProjection_le Γ z x).trans (mem_closedBall.mp hz)
  · intro hy
    obtain ⟨z,rfl⟩ := orbitProjection_surjective Γ y
    obtain ⟨A,hA⟩ := exists_dist_orbitProjection_eq Γ x z
    refine ⟨A.val z,?_,orbitProjection_map Γ A z⟩
    rw [mem_closedBall,dist_comm,← hA,dist_comm]
    exact hy

include hfree in
/-- The local quotient isometry is onto the genuine metric ball, and its radius is
uniform in the representation and in the center on the unit sphere. -/
def closedBallOrbitIsometry (x : E) (r : ℝ) (hr : 4 * r * (Fintype.card Γ : ℝ) ≤ ‖x‖) :
    closedBall x r ≃ᵢ closedBall (orbitProjection Γ x) r := by
  let f (y : closedBall x r) : closedBall (orbitProjection Γ x) r :=
    ⟨orbitProjection Γ y.val,(dist_orbitProjection_le Γ y.val x).trans y.property⟩
  have hf : Isometry f := Isometry.of_dist_eq fun y z =>
    dist_orbitProjection_eq_on_closedBall Γ hfree hr y.property z.property
  refine ⟨Equiv.ofBijective f ⟨hf.injective,?_⟩,hf⟩
  intro y
  have hy : y.val ∈ orbitProjection Γ '' closedBall x r := by
    rw [image_closedBall_orbitProjection]
    exact y.property
  obtain ⟨z,hz,he⟩ := hy
  exact ⟨⟨z,hz⟩,Subtype.ext he⟩

theorem closedBallOrbitIsometry_center (x : E) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr : 4 * r * (Fintype.card Γ : ℝ) ≤ ‖x‖) :
    closedBallOrbitIsometry Γ hfree x r hr ⟨x,mem_closedBall_self hr₀⟩ =
      ⟨orbitProjection Γ x,mem_closedBall_self hr₀⟩ := rfl

include hfree in
/-- The universal radius at centers of norm one in (8.10), when the group order is at
most N. The quotient ball is isometric to an ordinary Euclidean ball of the same radius. -/
theorem exists_euclidean_ball_isometry_of_group_order_le {N : ℕ} (hN : 0 < N)
    (hcard : Fintype.card Γ ≤ N) {x : E} (hx : ‖x‖ = 1) :
    Nonempty (closedBall x (1/(4*(N:ℝ))) ≃ᵢ closedBall (orbitProjection Γ x) (1/(4*(N:ℝ)))) := by
  refine ⟨closedBallOrbitIsometry Γ hfree _ _ ?_⟩
  rw [hx]
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have h' : (Fintype.card Γ : ℝ) ≤ N := by exact_mod_cast hcard
  field_simp
  linarith

end DifferentialGeometry.FourManifold
