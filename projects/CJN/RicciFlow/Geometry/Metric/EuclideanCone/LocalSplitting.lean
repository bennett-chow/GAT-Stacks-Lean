/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.OverlappingBalls

/-! The exact, local-ball form of the cone-splitting principle for quantitative stratification. -/

noncomputable section

open WithLp

namespace Metric.ConeDilations

/-- Hilbert space has the quadratic radial law at the origin. -/
def ofInnerProductSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ConeDilations (0 : E) where
  dilate c _ x := c • x
  dist_sq c hc x y := by
    simp only [dist_eq_norm, sub_zero, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc, real_inner_smul_left]
    ring

/-- The quadratic radial law is preserved by the L² product. -/
def withLpProd {X Y : Type*} [MetricSpace X] [MetricSpace Y] {p : X} {q : Y}
    (P : ConeDilations p) (Q : ConeDilations q) : ConeDilations (toLp 2 (p, q)) where
  dilate c hc x := toLp 2 (P.dilate c hc x.fst, Q.dilate c hc x.snd)
  dist_sq c hc x y := by
    simp only [prod_dist_sq_eq_of_L2, toLp_fst, toLp_snd, P.dist_sq, Q.dist_sq]
    ring

end Metric.ConeDilations

namespace Metric.SplitCone

variable {k : ℕ} {Z W : Type*} [MetricSpace Z] [MetricSpace W]

/-- A split metric cone satisfies the global dilation law at its distinguished vertex. -/
def coneDilations : ConeDilations (vertex : SplitCone k Z) :=
  (ConeDilations.ofInnerProductSpace _).withLpProd EuclideanCone.coneDilations

/-- Suppose the ball centered at a point off the k-axis is a based cone ball,
and the old vertex lies strictly inside it. Then the entire original model already
has a pointed (k+1)-splitting, with the cone over a closed subset of its original link. -/
def splitOfOverlappingConeBall (x : SplitCone k Z) (hx : EuclideanCone.vertex ≠ x.snd)
    {R : ℝ} (hR : dist vertex x < R)
    (e : closedBall x R ≃ᵢ closedBall (EuclideanCone.vertex : EuclideanCone W) R)
    (he : (e ⟨x, mem_closedBall_self (dist_nonneg.trans hR.le)⟩).val = EuclideanCone.vertex) :
    SplitCone (k + 1) (EuclideanCone.equator x.snd) ≃ᵢ SplitCone k Z :=
  splitOfDilations x hx (coneDilations.ofOverlappingConeBall hR e he)

theorem splitOfOverlappingConeBall_vertex (x : SplitCone k Z) (hx : EuclideanCone.vertex ≠ x.snd)
    {R : ℝ} (hR : dist vertex x < R)
    (e : closedBall x R ≃ᵢ closedBall (EuclideanCone.vertex : EuclideanCone W) R)
    (he : (e ⟨x, mem_closedBall_self (dist_nonneg.trans hR.le)⟩).val = EuclideanCone.vertex) :
    splitOfOverlappingConeBall x hx hR e he vertex = vertex :=
  splitOfDilations_vertex x hx _

end Metric.SplitCone
