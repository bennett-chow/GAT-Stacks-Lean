/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.NoSingularMidpoint
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.Regular

/-! # Compactness of the full minimizing lens in the regular locus

Every point that realizes equality in the endpoint triangle inequality is
regular when the endpoints are regular. Near a putative singular point choose
equidistant points on the two minimizing arms and apply the local strict shortcut.
-/

noncomputable section
open Filter Set Metric
open scoped Topology
namespace BryantOrbifold.RiemannianMetric
variable {X : Type*} [MetricSpace X] {A : Atlas X} (g : RiemannianMetric A)

/-- The exact triangle-equality locus contains every minimizing segment
between the endpoints, including when there are multiple minimizers. -/
def minimizingLens (x y : X) : Set X := {z | dist x z + dist z y = dist x y}

/-- A central point of any minimizing lens with regular endpoints is regular. -/
theorem regular_of_mem_minimizingLens (hd : ∀ u v, edist u v = g.lengthEDist u v)
    (harm : ∀ a b : X, ∀ s : ℝ, 0 ≤ s → s ≤ dist a b →
      ∃ w : X, dist a w = s ∧ dist w b = dist a b - s)
    {x y : X} (hx : A.Regular x) (hy : A.Regular y) {z : X} (hz : z ∈ minimizingLens x y) :
    A.Regular z := by
  by_contra hsing
  have hzx : z ≠ x := fun h => hsing (h ▸ hx)
  have hzy : z ≠ y := fun h => hsing (h ▸ hy)
  obtain ⟨W,hW,hshort⟩ := g.exists_nhds_strict_shortcut z hsing
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hW
  let s := min r (min (dist z x) (dist z y)) / 2
  have hpos := lt_min hr (lt_min (dist_pos.mpr hzx) (dist_pos.mpr hzy))
  have hs : 0 < s := half_pos hpos
  have hl : s < min r (min (dist z x) (dist z y)) := half_lt_self hpos
  obtain ⟨u,hu,hux⟩ := harm z x s hs.le (hl.le.trans ((min_le_right ..).trans (min_le_left ..)))
  obtain ⟨v,hv,hvy⟩ := harm z y s hs.le (hl.le.trans ((min_le_right ..).trans (min_le_right ..)))
  have hsr := hl.trans_le (min_le_left ..)
  have hlen {w : X} (hw : dist z w = s) : g.lengthEDist z w = ENNReal.ofReal s := by
    rw [← hd,edist_dist,hw]
  have hW' {w : X} (hw : dist z w = s) : w ∈ W :=
    hball (mem_ball.mpr ((dist_comm w z).trans hw ▸ hsr))
  have h := hshort u (hW' hu) v (hW' hv) s hs (hlen hu) (hlen hv)
  rw [← hd,edist_dist,ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h
  change dist x z + dist z y = dist x y at hz
  linarith [dist_triangle x u y, dist_triangle u v y, dist_comm u x, dist_comm x z]

/-- In a proper ambient space the entire lens lifts to one compact subset of
the regular manifold. This permits an auxiliary complete metric equal to the
physical metric near every ambient minimizer at once. -/
theorem isCompact_regular_minimizingLens [ProperSpace X]
    (hd : ∀ u v, edist u v = g.lengthEDist u v)
    (harm : ∀ a b : X, ∀ s : ℝ, 0 ≤ s → s ≤ dist a b →
      ∃ w : X, dist a w = s ∧ dist w b = dist a b - s)
    (x y : A.regularOpen) : IsCompact ((Subtype.val : A.regularOpen → X) ⁻¹'
      minimizingLens x.val y.val) := by
  have hK : IsCompact (minimizingLens x.val y.val) := by
    apply (isCompact_closedBall x.val (dist x.val y.val)).of_isClosed_subset
    · exact isClosed_eq ((continuous_const.dist continuous_id).add
        (continuous_id.dist continuous_const)) continuous_const
    · intro z hz
      change dist x.val z + dist z y.val = dist x.val y.val at hz
      rw [mem_closedBall,dist_comm]
      linarith [dist_nonneg (x := z) (y := y.val)]
  apply Topology.IsInducing.subtypeVal.isCompact_preimage' hK
  intro z hz
  exact ⟨⟨z,g.regular_of_mem_minimizingLens hd harm x.2 y.2 hz⟩,rfl⟩

end BryantOrbifold.RiemannianMetric
