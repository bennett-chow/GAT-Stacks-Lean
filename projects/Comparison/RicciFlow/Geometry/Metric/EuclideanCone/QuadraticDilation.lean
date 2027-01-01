/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.Dilation

/-! The squared cosine law for radial dilation, in a form invariant under all isometries. -/

noncomputable section

namespace Metric

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- A positive dilation around p characterized by its squared distance from every test point.
On a Euclidean metric cone this identity is precisely the ordinary law of cosines. -/
structure ConeDilations (p : X) where
  dilate : (c : ℝ) → 0 < c → X → X
  dist_sq (c : ℝ) (hc : 0 < c) (x y : X) :
    dist (dilate c hc x) y ^ 2 =
      c * dist x y ^ 2 + (c ^ 2 - c) * dist x p ^ 2 + (1 - c) * dist y p ^ 2

/-- Genuine radial homotheties in the cosine-law metric. -/
def EuclideanCone.coneDilations : ConeDilations (EuclideanCone.vertex : EuclideanCone Y) where
  dilate := EuclideanCone.dilate
  dist_sq c hc x y := by
    cases x with
    | vertex => simp [dist_comm vertex y]; ring
    | ray r u =>
      cases y with
      | vertex => simp [EuclideanCone.radius, EuclideanCone.dilate]; ring
      | ray s v =>
        simp only [EuclideanCone.dilate, dist_ray_ray, dist_vertex_right, radius]
        rw [coneDistance_sq (by exact mul_nonneg hc.le r.property.le) s.property.le,
          coneDistance_sq r.property.le s.property.le]
        dsimp
        ring

/-- Transport the complete dilation identity across an isometric equivalence. -/
def ConeDilations.pullback {p : Y} (D : ConeDilations p) (e : X ≃ᵢ Y) (o : X) (ho : e o = p) :
    ConeDilations o where
  dilate c hc x := e.symm (D.dilate c hc (e x))
  dist_sq c hc x y := by
    simpa only [← ho, e.dist_eq, ← e.dist_eq (e.symm _) y, e.apply_symm_apply] using
      D.dist_sq c hc (e x) (e y)

end Metric
