import DifferentialGeometry.Topology.LocalDegree.BallPerturbation

open Set Metric

namespace DifferentialGeometry.LocalDegree

variable {d : ℕ} {a : EuclideanSpace ℝ (Fin (d + 1))} {r : ℝ}
  (hr : 0 < r) (f : C(closedBall a r, EuclideanSpace ℝ (Fin (d + 1))))
  (hf : ∀ x : closedBall a r, x.val ∈ sphere a r → f x ≠ 0)

theorem zero_mem_interior_range_of_euclideanBallDegree_ne_zero
    (hdeg : euclideanBallDegree hr f hf ≠ 0) :
    0 ∈ interior (range f) := by
  obtain ⟨δ, hδ, hstable⟩ :=
    exists_pos_euclideanBallDegree_eq_of_boundary_norm_lt hr f hf
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨δ, hδ, ?_⟩)
  intro y hy
  let g : C(closedBall a r, EuclideanSpace ℝ (Fin (d + 1))) :=
    ⟨fun x => f x - y, f.continuous.sub continuous_const⟩
  have hclose (x : closedBall a r) : ‖g x - f x‖ < δ := by
    simpa [g, sub_sub_cancel_left, norm_neg, mem_ball, dist_zero_right] using hy
  obtain ⟨hg, heq⟩ := hstable g (fun x _ => hclose x)
  by_contra hnot
  apply hdeg
  rw [heq]
  apply euclideanBallDegree_eq_zero_of_nonzero
  intro x hx
  apply hnot
  exact ⟨x, sub_eq_zero.mp hx⟩

end DifferentialGeometry.LocalDegree
