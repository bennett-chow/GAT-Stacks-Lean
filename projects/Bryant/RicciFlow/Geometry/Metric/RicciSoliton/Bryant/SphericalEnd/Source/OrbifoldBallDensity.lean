/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.LocalQuotient
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.CanonicalVolume
import RicciFlow.Geometry.Measure.LocalSmallBallRatio

/-! # The metric volume density at an isolated orbifold point -/
noncomputable section
open Set Filter Metric Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Topology Manifold ENNReal
namespace BryantOrbifold.RiemannianMetric
variable {X : Type*} [MetricSpace X] {A : Atlas X} (g : RiemannianMetric A)
  (hlen : ∀ x y, edist x y = g.lengthEDist x y)

include hlen in
/-- At small radius every downstairs metric ball at a chart center has the genuine
upstairs Riemannian ball as full inverse image. This includes every sheet of the chart. -/
theorem eventually_centerBall_preimage (p : X) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ball p r ⊆ range (A.chart p).project ∧
      (A.chart p).project ⁻¹' ball p r = riemannianBallOf (g.lift p) (A.chart p).origin r := by
  let c := A.chart p
  let o := c.origin
  obtain ⟨U, hU, he⟩ := g.exists_chartEDist_quotient_nhds p
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp hU
  let W := c.project '' ball o δ
  have hW : W ∈ 𝓝 p := by
    apply (c.open_project _ isOpen_ball).mem_nhds
    exact ⟨o, mem_ball_self hδ, A.center p⟩
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp hW
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)] with r hr hrR
  have hr₀ : 0 < r := hr
  have hrW : ball p r ⊆ W := (ball_subset_ball (show r < R from hrR).le).trans hsub
  refine ⟨hrW.trans (image_subset_range _ _), ?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨w, hw, heq⟩ := hrW hz
    obtain ⟨a, _, ha⟩ := (c.fibers w z).mp heq
    have hn : ‖z.val‖ = ‖w.val‖ := by rw [← ha, LinearIsometryEquiv.norm_map]
    have hw' : ‖w.val‖ < δ := by
      change dist w.val (0 : V) < δ at hw
      simpa only [dist_zero_right] using hw
    have hzU : z ∈ U := hd (by
      change dist z.val (0 : V) < δ
      simpa only [dist_zero_right, hn] using hw')
    have hoU : o ∈ U := hd (mem_ball_self hδ)
    have hdist := he o hoU z hzU
    have hm (a : c.group) : c.move a.val o = o := Subtype.ext (map_zero _)
    change g.lengthEDist (c.project o) (c.project z) =
      ⨅ a : c.group, g.chartEDist p (c.move a.val o) z at hdist
    simp only [hm, iInf_const] at hdist
    change riemannianEDistOf (g.lift p) c.origin z < ENNReal.ofReal r
    rw [← g.chartEDist_eq, ← hdist, A.center, ← hlen]
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (dist_nonneg)]
    exact (dist_comm p (c.project z)) ▸ hz
  · intro hz
    have hle := g.lengthEDist_le_chartEDist p o z
    rw [A.center, ← hlen] at hle
    have hl := hle.trans_lt (show g.chartEDist p o z < ENNReal.ofReal r from hz)
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg] at hl
    simpa only [mem_preimage, mem_ball, dist_comm] using hl

include hlen in
/-- The ordinary four-dimensional small-ball coefficient is divided by the exact order
of the effective isotropy group, with the intrinsic metric and the actual chart volume. -/
theorem tendsto_centerBall_volume_ratio (p : X) {μ : @Measure X (borel X)}
    (hμ : g.HasVolume μ) :
    Tendsto (fun r : ℝ => (μ (ball p r)).toReal / r^4)
      (𝓝[>] 0) (𝓝 ((euclideanUnitBallVolume 4).toReal / Nat.card (A.chart p).group)) := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let c := A.chart p
  let : ConnectedSpace c.Domain :=
    Subtype.connectedSpace (isConnected_ball (x := (0 : V)) c.radius_pos)
  let : NeZero (Module.finrank ℝ V) := ⟨by simp⟩
  have ht := Geometry.Measure.tendsto_localBall_realVolume_div_pow (g.lift p) c.origin
  have hd : Module.finrank ℝ V = 4 := by simp
  rw [hd] at ht
  apply (ht.div_const (Nat.card c.group : ℝ)).congr'
  filter_upwards [g.eventually_centerBall_preimage hlen p] with r hr
  rw [hμ p _ isOpen_ball.measurableSet hr.1, hr.2, ENNReal.toReal_div, ENNReal.toReal_natCast]
  ring

end BryantOrbifold.RiemannianMetric
