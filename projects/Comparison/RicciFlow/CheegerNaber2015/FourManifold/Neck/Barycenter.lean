/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.FlatAnnulus.EuclideanBalls
import Mathlib.Analysis.Convex.Combination

/-! The local convex combinations in the flat quotient in equations (8.48)–(8.51). -/
noncomputable section
open Set Metric Finset
namespace DifferentialGeometry.FourManifold
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (Γ : Subgroup (E ≃ₗᵢ[ℝ] E)) [Fintype Γ]
variable (hfree : ∀ A : Γ, A ≠ 1 → ∀ x : E, A.val x = x → x = 0)

/-- Averaging in a Euclidean lift and projecting the result back to the actual orbit space. -/
def projectedAverage (w : ι → ℝ) (z : ι → E) : euclideanOrbitSpace Γ :=
  orbitProjection Γ (∑ i, w i • z i)

/-- A change of common lift acts on the result by the same deck transformation. -/
theorem projectedAverage_deck (A : Γ) (w : ι → ℝ) (z : ι → E) :
    projectedAverage Γ w (fun i => A.val (z i)) = projectedAverage Γ w z := by
  unfold projectedAverage
  rw [← orbitProjection_map Γ A (∑ i, w i • z i), map_sum]
  simp only [map_smul]

include hfree in
omit [Fintype ι] in
/-- If quotient samples lie within an embedded quotient ball, they have a unique simultaneous
lift to the corresponding Euclidean ball around a prescribed lift of its center. -/
theorem existsUnique_orbit_lifts {x : E} {r : ℝ} (hr : 4 * r * (Fintype.card Γ : ℝ) ≤ ‖x‖)
    (y : ι → euclideanOrbitSpace Γ) (hy : ∀ i, y i ∈ closedBall (orbitProjection Γ x) r) :
    ∃! z : ι → E, (∀ i, z i ∈ closedBall x r) ∧ ∀ i, orbitProjection Γ (z i) = y i := by
  let e := closedBallOrbitIsometry Γ hfree x r hr
  let z (i : ι) := (e.symm ⟨y i,hy i⟩).val
  have hz (i : ι) : z i ∈ closedBall x r := (e.symm ⟨y i,hy i⟩).property
  have he (i : ι) : orbitProjection Γ (z i) = y i :=
    congrArg Subtype.val (e.apply_symm_apply ⟨y i,hy i⟩)
  refine ⟨z,⟨hz,he⟩,?_⟩
  intro z' h'
  funext i
  apply dist_eq_zero.mp
  rw [← dist_orbitProjection_eq_on_closedBall Γ hfree hr (h'.1 i) (hz i), h'.2 i, he, dist_self]

include hfree in
/-- Lifts chosen using two nearby centers define the same average on the overlap. A larger
embedded ball at the first center contains both lifted configurations after one common deck
transformation. The estimate is independent of how many charts meet. -/
theorem projectedAverage_eq_on_overlap {x x' : E} {r r' D : ℝ}
    (hcover : r ≤ D) (hsep : 4 * D * (Fintype.card Γ : ℝ) ≤ ‖x‖)
    (hnear : dist (orbitProjection Γ x') (orbitProjection Γ x) + r' ≤ D)
    (w : ι → ℝ) (z z' : ι → E) (hz : ∀ i, z i ∈ closedBall x r)
    (hz' : ∀ i, z' i ∈ closedBall x' r')
    (he : ∀ i, orbitProjection Γ (z i) = orbitProjection Γ (z' i)) :
    projectedAverage Γ w z = projectedAverage Γ w z' := by
  obtain ⟨A,hA⟩ := exists_dist_orbitProjection_eq Γ x x'
  have hl (i : ι) : A.val (z' i) ∈ closedBall x D := by
    rw [mem_closedBall]
    apply (dist_triangle _ (A.val x') _).trans
    rw [A.val.dist_map, dist_comm (A.val x'), ← hA, dist_comm (orbitProjection Γ x)]
    linarith [show dist (z' i) x' ≤ r' from hz' i]
  have hh (i : ι) : z i = A.val (z' i) := by
    apply dist_eq_zero.mp
    rw [← dist_orbitProjection_eq_on_closedBall Γ hfree hsep (closedBall_subset_closedBall hcover
      (hz i)) (hl i), orbitProjection_map, he, dist_self]
  exact (congrArg (projectedAverage Γ w) (funext hh)).trans (projectedAverage_deck Γ A w z')

/-- Convex weights keep the averaged point in the same local quotient ball. -/
theorem projectedAverage_mem_closedBall {x : E} {r : ℝ} (w : ι → ℝ) (z : ι → E)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hz : ∀ i, z i ∈ closedBall x r) :
    projectedAverage Γ w z ∈ closedBall (orbitProjection Γ x) r := by
  apply (dist_orbitProjection_le Γ _ _).trans
  exact (convex_closedBall x r).sum_mem (fun i _ => hw i) hs (fun i _ => hz i)

end DifferentialGeometry.FourManifold
