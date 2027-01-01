/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.SmoothParameters

/-! Smooth right inverses of the joint slice parameters on each positive-radius ray. -/
noncomputable section
open Metric Manifold Set Filter WithLp
open scoped ContDiff Manifold Topology
namespace Metric.SplitCone
open DifferentialGeometry
variable {n k : ℕ} {Z : Type*} [MetricSpace Z]
local notation "Axes" => EuclideanSpace ℝ (Fin k)

/-- Squared distances from a fixed angular sheet to every ambient landmark are smooth
functions of the horizontal coordinate and total squared radius away from the axis. -/
theorem contDiffAt_sq_dist_annularCoordinates {s : Axes × ℝ} (hs : ‖s.1‖ ^ 2 < s.2)
    (z : Z) (q : SplitCone k Z) :
    ContDiffAt ℝ ∞ (fun y => dist (annularCoordinates (y, z)) q ^ 2) s := by
  let r (y : Axes × ℝ) := Real.sqrt (y.2 - ‖y.1‖ ^ 2)
  have hR : ContDiffAt ℝ ∞ r s :=
    (contDiffAt_snd.sub (contDiffAt_fst.norm_sq ℝ)).sqrt (sub_pos.mpr hs).ne'
  have hpos : 0 < r s := Real.sqrt_pos.mpr (sub_pos.mpr hs)
  have hr : ∀ᶠ y in 𝓝 s, 0 < r y := hR.continuousAt (Ioi_mem_nhds hpos)
  have ha : ContDiffAt ℝ ∞ (fun y : Axes × ℝ => dist y.1 q.fst ^ 2) s := by
    simp only [dist_eq_norm]
    exact (contDiffAt_fst.sub contDiffAt_const).norm_sq ℝ
  cases hq : q.snd with
  | vertex =>
    apply (ha.add (hR.pow 2)).congr_of_eventuallyEq
    filter_upwards [hr] with y hy
    simp only [prod_dist_sq_eq_of_L2, annularCoordinates, toLp_fst, toLp_snd,
      hq, EuclideanCone.dist_vertex_right, EuclideanCone.radius_ofPolar, r] at *
    rw [max_eq_left hy.le]
  | ray t w =>
    have hcs : ContDiffAt ℝ ∞ (fun y => 2 * r y * t.val *
        Real.cos (min Real.pi (dist z w))) s :=
      ((contDiffAt_const.mul hR).mul contDiffAt_const).mul contDiffAt_const
    have hsum := ha.add (((hR.pow 2).add (contDiffAt_const (c := t.val ^ 2))).sub hcs)
    apply hsum.congr_of_eventuallyEq
    filter_upwards [hr] with y hy
    rw [prod_dist_sq_eq_of_L2]
    change dist y.1 q.fst ^ 2 + dist (EuclideanCone.ofPolar (r y) z) q.snd ^ 2 = _
    rw [hq, EuclideanCone.ofPolar_pos hy, EuclideanCone.dist_ray_ray,
      coneDistance_sq (by exact hy.le) t.property.le]

/-- The section obtained by fixing the angular coordinate is smooth in every smooth
ambient metric chart through its center. -/
theorem contDiffAt_annularSection {s : Axes × ℝ} (hs : ‖s.1‖ ^ 2 < s.2) (z : Z)
    [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
    (C : RiemannianModelChart n (annularCoordinates (s, z))) :
    ContDiffAt ℝ ∞ (fun y => C.chart (annularCoordinates (y, z))) s := by
  apply C.contDiffAt_comp_of_sq_dist
    ((continuous_annularCoordinates.comp (continuous_id.prodMk continuous_const)).continuousAt) rfl
  exact Eventually.of_forall (contDiffAt_sq_dist_annularCoordinates hs z)

end Metric.SplitCone
