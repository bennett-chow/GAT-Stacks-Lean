import RicciFlow.CheegerNaber2015.CodimensionTwo.Selection.PenalizedMinimum
import RicciFlow.CheegerNaber2015.CodimensionTwo.FiberMinimum
import DifferentialGeometry.Geometry.Metric.Distance.Topology

/-! Interior point picking on shrinking-radius good fibers. -/

noncomputable section
open Manifold Set Metric
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry
open Geometry.Riemannian
local notation "Euc" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)]
  [SigmaCompactSpace M] [ConnectedSpace M] [NeZero (Module.finrank ℝ (Euc n))]

/-- A near-center finite value of a positive lower semicontinuous radius yields a
center on the same exact fiber, at distance less than 1/2 from the basepoint.
On radius-tR balls the loss in the ratio to its center radius t is at most 4hR.
Here h is the radius at the starting point, which tends to zero in the blowup. -/
theorem exists_interior_radius_on_expanding_fiber_balls
    (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g) (p : M)
    {F : Type*} [TopologicalSpace F] [T1Space F] (u : M → F) (s : F)
    (hu : ContinuousOn u (riemannianBallOf g p 2)) (f : M → ℝ≥0∞)
    (hf : LowerSemicontinuous f) (hpos : ∀ z ∈ riemannianBallOf g p 1, u z = s → 0 < f z)
    {w : M} (hw : w ∈ riemannianBallOf g p (1 / 4)) (hws : u w = s) {h : ℝ}
    (hfw : f w = ENNReal.ofReal h) :
    ∃ x ∈ riemannianBallOf g p (1 / 2), u x = s ∧ ∃ t : ℝ, 0 < t ∧ t ≤ h ∧
      f x = ENNReal.ofReal t ∧ ∀ R : ℝ, 0 < R → 4 * h * R ≤ 1 →
        ∀ y ∈ riemannianBallOf g x (t * R), u y = s →
          ENNReal.ofReal (t * (1 - 4 * h * R)) ≤ f y := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  have hb (z : M) (r : ℝ) : riemannianBallOf g z r = ball z r := by
    ext y
    change edist z y < ENNReal.ofReal r ↔ dist y z < r
    rw [edist_dist, dist_comm z y, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg]
  have hc : riemannianClosedBallOf g w (1 / 4) = closedBall w (1 / 4) := by
    ext y
    change edist w y ≤ ENNReal.ofReal (1 / 4) ↔ dist y w ≤ 1 / 4
    rw [edist_dist, dist_comm w y, ENNReal.ofReal_le_ofReal_iff (by norm_num : 0 ≤ (1 / 4 : ℝ))]
  rw [hb] at hw
  let K := closedBall w (1 / 4) ∩ u ⁻¹' {s}
  have hsmall : closedBall w (1 / 4) ⊆ ball p (1 / 2) := by
    intro z hz
    exact (dist_triangle z w p).trans_lt (by linarith only [mem_closedBall.mp hz, mem_ball.mp hw])
  have hsub : closedBall w (1 / 4) ⊆ riemannianBallOf g p 2 := by
    rw [hb]
    exact hsmall.trans (ball_subset_ball (by norm_num))
  have hcpt : IsCompact (closedBall w (1 / 4)) := hc ▸ hg.closedEBall_isCompact w (1 / 4)
  have hK : IsCompact K := hcpt.of_isClosed_subset
    ((hu.mono hsub).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton)
    inter_subset_left
  have hposK (z) (hz : z ∈ K) : 0 < f z := by
    apply hpos z _ hz.2
    rw [hb]
    exact ball_subset_ball (by norm_num) (hsmall hz.1)
  have hwK : w ∈ K := ⟨mem_closedBall_self (by norm_num), hws⟩
  have hh : 0 < h := ENNReal.ofReal_pos.mp (hfw ▸ hposK w hwK)
  obtain ⟨x, hx, t, ht, htx, _, hroom, hbound⟩ :=
    exists_penalized_radius_min hK hwK (hf.lowerSemicontinuousOn K) hposK hfw
      (show 0 ≤ 4 * h by positivity)
  have hth : t ≤ h := by
    linarith [mul_nonneg (by positivity : 0 ≤ 4 * h) (dist_nonneg (x := w) (y := x))]
  refine ⟨x, (hb _ _ ▸ hsmall hx.1), hx.2, t, ht, hth, htx, ?_⟩
  intro R hR hRle y hy hys
  rw [hb, mem_ball, dist_comm] at hy
  have hdist : dist w x + t * R ≤ 1 / 4 := by
    apply (le_of_mul_le_mul_left _ (by positivity : 0 < 4 * h))
    nlinarith only [hroom, mul_le_mul_of_nonneg_left hRle ht.le]
  have hyK : y ∈ K := ⟨by
    rw [mem_closedBall, dist_comm]
    exact (dist_triangle w x y).trans (by linarith), hys⟩
  refine (ENNReal.ofReal_le_ofReal ?_).trans (hbound y hyK)
  nlinarith only [mul_le_mul_of_nonneg_left hy.le (by positivity : 0 ≤ 4 * h)]

end DifferentialGeometry
