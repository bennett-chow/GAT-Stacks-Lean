/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.DilationLaws

/-! A based isometry of finite closed balls into a cone supplies the exact radial law
up to the edge of the source ball. Dilation may enlarge or shrink the radius. -/

noncomputable section

namespace Metric.ConeDilations

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- A local cone chart on a closed ball produces the radial image when both the old
and the new radius fit, and fixes its squared distances to every point in the ball. -/
theorem exists_dilate_on_closedBall (q : X) {R : ℝ} (hR : 0 ≤ R)
    (e : closedBall q R ≃ᵢ closedBall (EuclideanCone.vertex : EuclideanCone Y) R)
    (he : (e ⟨q, mem_closedBall_self hR⟩).val = EuclideanCone.vertex)
    {x : X} (hx : x ∈ closedBall q R) {c : ℝ} (hc : 0 < c) (hcx : c * dist x q ≤ R) :
    ∃ w : X, ∀ y ∈ closedBall q R, dist w y ^ 2 = c * dist x y ^ 2 +
      (c ^ 2 - c) * dist x q ^ 2 + (1 - c) * dist y q ^ 2 := by
  let P := EuclideanCone.coneDilations (Y := Y)
  let xx : closedBall q R := ⟨x, hx⟩
  have hrad (y : closedBall q R) : dist (e y).val EuclideanCone.vertex = dist y.val q := by
    calc
      _ = dist (e y).val (e ⟨q, mem_closedBall_self hR⟩).val := congrArg (dist (e y).val) he.symm
      _ = _ := e.dist_eq y ⟨q, mem_closedBall_self hR⟩
  let w := P.dilate c hc (e xx).val
  have hw : w ∈ closedBall EuclideanCone.vertex R := by
    change dist (P.dilate c hc (e xx).val) EuclideanCone.vertex ≤ R
    rw [P.dist_dilate_center, hrad]
    exact hcx
  refine ⟨(e.symm ⟨w, hw⟩).val, fun y hy => ?_⟩
  let yy : closedBall q R := ⟨y, hy⟩
  have hd : dist (e.symm ⟨w, hw⟩).val y = dist w (e yy).val := by
    change dist (e.symm ⟨w, hw⟩) yy = dist (⟨w, hw⟩ : closedBall _ R) (e yy)
    rw [← e.dist_eq, e.apply_symm_apply]
  rw [hd]
  change dist (P.dilate c hc (e xx).val) (e yy).val ^ 2 = _
  rw [P.dist_sq, hrad, hrad, show dist (e xx).val (e yy).val = dist x y from e.dist_eq _ _]

end Metric.ConeDilations
