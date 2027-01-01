import DifferentialGeometry.Topology.Manifold.BallBoundaryCoordinates
import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas

/-! # Smooth-domain atlas on the actual closed ball in a smooth ball chart -/

open Set Metric Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace DifferentialGeometry.Topology.BallChart

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M]
  (c : BallChart (n + 1) (𝓡 (n + 1)) M)

private def inwardBallChart (z : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    PartialDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) M
      (EuclideanSpace ℝ (Fin (n + 1))) ∞ :=
  (c.radialBoundaryChart z).trans
    (ContinuousLinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1))).toDiffeomorph.toPartialDiffeomorph

omit [IsManifold (𝓡 (n + 1)) ∞ M] in
private theorem inwardBallChart_mem_iff
    (z : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) {x : M}
    (hx : x ∈ (inwardBallChart c z).source) :
    x ∈ c.chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↔
      0 ≤ inwardBallChart c z x 0 := by
  have hxrad : x ∈ (c.radialBoundaryChart z).source := hx.1
  have hxt : x ∈ c.chart.target := hxrad.1.1.1
  change _ ↔ 0 ≤ -(c.radialBoundaryChart z x 0)
  rw [c.radialBoundaryChart_zero]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hs : y ∈ c.chart.source := c.closedBall_subset_source
      (closedBall_subset_closedBall (by norm_num) hy)
    have he : ‖c.chart.symm.toPartialEquiv (c.chart.toPartialEquiv y)‖ = ‖y‖ :=
      congrArg norm (c.chart.toPartialEquiv.left_inv hs)
    change 0 ≤ -(‖c.chart.symm (c.chart y)‖ - 1)
    have hh : ‖y‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hy
    rw [he]
    linarith
  · intro h
    refine ⟨c.chart.symm x, ?_, c.chart.right_inv hxt⟩
    rw [mem_closedBall, dist_zero_right]
    linarith

/-- A closed ball described by an actual smooth ball chart has a smooth boundary
atlas on its literal image subtype. No boundary atlas is assumed as input. -/
def closedBallAtlas :
    SmoothBoundaryAtlas (𝓡 (n + 1)) (n + 1)
      (c.chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  classical
  let K := c.chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  have hcharts : ∀ x : K, ∃ φ : PartialDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) M
      (EuclideanSpace ℝ (Fin (n + 1))) ∞,
      x.val ∈ φ.source ∧ ∀ y ∈ φ.source, y ∈ K ↔ 0 ≤ φ y 0 := by
    intro x
    obtain ⟨y, hy, hxy⟩ := x.property
    by_cases hlt : ‖y‖ < 1
    · have hxopen : x.val ∈ c.chart '' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
        ⟨y, by simpa only [mem_ball, dist_zero_right] using hlt, hxy⟩
      obtain ⟨φ, hxφ, hsub, hpos⟩ := exists_positiveChart_of_mem_open (n := n + 1)
        c.isOpen_chart_image_ball hxopen
      refine ⟨φ, hxφ, fun q hq => iff_of_true ?_ (hpos q hq).le⟩
      exact image_mono ball_subset_closedBall (hsub hq)
    · have hyunit : ‖y‖ = 1 := le_antisymm
        (by simpa only [mem_closedBall, dist_zero_right] using hy) (le_of_not_gt hlt)
      let z : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
        ⟨y, by simpa only [mem_sphere, dist_zero_right] using hyunit⟩
      refine ⟨inwardBallChart c z, ?_, fun q hq => inwardBallChart_mem_iff c z hq⟩
      refine ⟨?_, mem_univ _⟩
      rw [← hxy]
      exact c.chart_sphere_mem_radialBoundaryChart_source z
  choose φ hφ hiff using hcharts
  exact ⟨φ, hφ, hiff⟩

end DifferentialGeometry.Topology.BallChart

namespace IndexTheory

/-- The literal unit closed ball carries the smooth boundary atlas obtained
from its Euclidean identity chart. -/
def unitClosedBallAtlas (n : ℕ) :
    DifferentialGeometry.Topology.SmoothBoundaryAtlas (𝓡 (n + 1)) (n + 1)
      (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  let c : DifferentialGeometry.Topology.BallChart (n + 1) (𝓡 (n + 1))
      (EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨(Diffeomorph.refl (𝓡 (n + 1)) (EuclideanSpace ℝ (Fin (n + 1))) ∞).toPartialDiffeomorph,
      subset_univ _⟩
  have C := c.closedBallAtlas
  change DifferentialGeometry.Topology.SmoothBoundaryAtlas (𝓡 (n + 1)) (n + 1)
    (id '' closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) at C
  simpa only [image_id] using C

end IndexTheory
