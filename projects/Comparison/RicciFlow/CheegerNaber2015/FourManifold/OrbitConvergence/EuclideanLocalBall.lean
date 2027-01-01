import RicciFlow.CheegerNaber2015.FourManifold.PinchedQuotient.Observation
import RicciFlow.CheegerNaber2015.CodimensionTwo.EuclideanRegularity.TangentScale
import RicciFlow.CheegerNaber2015.FourManifold.GoodAnnuli.MovingPoints

/-! # Exact finite Euclidean observations away from a finite orthogonal quotient vertex -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace DifferentialGeometry.FourManifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (Γ : Subgroup (E ≃ₗᵢ[ℝ] E)) [Fintype Γ]
  (hfree : ∀ A : Γ, A ≠ 1 → ∀ x : E, A.val x = x → x = 0)

include hfree in
/-- The Euclidean orbit-space ball away from the vertex gives a centered finite observation
with any nonnegative additive error. Its observation radius depends only on the distance to
the vertex and the cardinality of the group. -/
theorem hasOpenBallApproximation_of_orbit_interior {y : euclideanOrbitSpace Γ} {r ε : ℝ}
    (hr : 0 < r) (hε : 0 ≤ ε)
    (hy : 4 * r * (Fintype.card Γ : ℝ) ≤ dist y (orbitProjection Γ 0)) :
    HasOpenBallApproximation y (0 : E) r ε := by
  obtain ⟨x,rfl⟩ := orbitProjection_surjective Γ y
  rw [dist_to_orbit_origin] at hy
  let e := closedBallOrbitIsometry Γ hfree x r hy
  have hb : e ⟨x, mem_closedBall_self hr.le⟩ = ⟨orbitProjection Γ x, mem_closedBall_self hr.le⟩ :=
    closedBallOrbitIsometry_center Γ hfree x hr.le hy
  let lift (z : ball (orbitProjection Γ x) r) : closedBall x r :=
    e.symm ⟨z.val, ball_subset_closedBall z.property⟩
  refine ⟨fun z => (lift z : E) - x, ?_, ?_, ?_⟩
  · intro z hz
    have he : lift z = ⟨x, mem_closedBall_self hr.le⟩ := by
      apply e.injective
      rw [hb]
      change e (e.symm _) = _
      rw [e.apply_symm_apply]
      exact Subtype.ext hz
    simp [he]
  · intro z w
    have hd : dist (lift z : E) (lift w : E) = dist z w := e.symm.dist_eq _ _
    simpa only [dist_sub_right, hd, sub_self, abs_zero] using hε
  · intro z hz
    have hzx : dist (z+x) x < r := by
      rw [dist_eq_norm, add_sub_cancel_right]
      have h := mem_ball.mp hz
      rw [dist_zero_right] at h
      linarith
    let a : closedBall x r := ⟨z+x, hzx.le⟩
    have hd : dist (e a).val (orbitProjection Γ x) = dist (z+x) x := by
      change dist (e a) (⟨orbitProjection Γ x, mem_closedBall_self hr.le⟩ :
        closedBall (orbitProjection Γ x) r) = _
      rw [← hb, e.dist_eq]
      rfl
    let w : ball (orbitProjection Γ x) r := ⟨(e a).val, mem_ball.mpr (hd.trans_lt hzx)⟩
    have he : lift w = a := e.symm_apply_apply a
    exact ⟨w, by simpa only [he, a, add_sub_cancel_right, dist_self] using hε⟩

end DifferentialGeometry.FourManifold
