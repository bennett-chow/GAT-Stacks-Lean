import RicciFlow.CheegerNaber2015.HarmonicRadius.ChartDistance
import RicciFlow.CheegerNaber2015.HarmonicRadius.UniformRadius
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.CoordinateMetric
import DifferentialGeometry.Geometry.Metric.RestrictionDistance
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness

/-! Equality of ambient distances and intrinsic harmonic-coordinate distances in a fixed collar. -/
noncomputable section
open Manifold Metric Set
open scoped Manifold ENNReal NNReal ContDiff
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric (𝓡 n) M} {o : M} {r s m L : ℝ}
  {φ : OpenPartialHomeomorph (Coordinates n) M}

/-- Points well inside the chart have the same distance in the full manifold and in the
smaller parameter ball with its pullback metric. The collar excludes ambient shortcuts. -/
theorem IsEllipticChart.coordinateEDist_eq_ambient (h : IsEllipticChart g m L o r φ)
    (hs : 0 < s) (hsr : s < r) (z w : coordinateBall n s)
    (hz : L * ‖(z : Coordinates n)‖ < s * m / 3)
    (hw : L * ‖(w : Coordinates n)‖ < s * m / 3) :
    riemannianEDistOf (h.chart.mono hs hsr.le).coordinateMetric z w =
      riemannianEDistOf g (φ z) (φ w) := by
  let H := h.chart.mono hs hsr.le
  let U : TopologicalSpace.Opens M := ⟨φ '' ball 0 s,
    φ.isOpen_image_of_subset_source isOpen_ball H.source_subset⟩
  let F : Diffeomorph (𝓡 n) (𝓡 n) (coordinateBall n s) U ∞ :=
    PartialDiffeomorph.toOpensDiffeo H.coordinateDiffeomorph Subset.rfl
  have he : ∀ (a b : coordinateBall n s),
      riemannianEDistOf H.coordinateMetric a b =
        riemannianEDistOf (g.restrictOpen U) (F a) (F b) := by
    intro a b
    exact riemannianEDistOf_pullbackMetricCross (g.restrictOpen U) F a b
  let c : ℝ≥0 := ⟨s * m, mul_nonneg hs.le h.ellipticity.lower_pos.le⟩
  have hc : (c : ℝ≥0∞) = ENNReal.ofReal (s * m) := (ENNReal.ofReal_eq_coe_nnreal c.property).symm
  have hc₃ : ((c / 3 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (s * m / 3) :=
    (ENNReal.ofReal_eq_coe_nnreal (c / 3 : ℝ≥0).property).symm
  have hball : {q | riemannianEDistOf g o q < c} ⊆ U := by
    intro q hq
    have hh : riemannianEDistOf g (φ 0) q < ENNReal.ofReal (s * m) := by
      rwa [h.chart.center, ← hc]
    exact (h.chart.mem_image_and_edist_symm_of_edist_lt h.ellipticity (0 : Coordinates n)
      hs (by simpa using hsr) hh).1
  have hin (v : coordinateBall n s) (hv : L * ‖(v : Coordinates n)‖ < s * m / 3) :
      riemannianEDistOf g o (F v) < (c / 3 : ℝ≥0) := by
    have h₀ : (0 : Coordinates n) ∈ ball 0 r := mem_ball_self h.chart.radius_pos
    have hle := h.chart.edist_map_le h.ellipticity h₀ (ball_subset_ball hsr.le v.property)
    rw [h.chart.center, edist_dist, dist_zero_left] at hle
    rw [hc₃]
    apply hle.trans_lt
    rw [← ENNReal.ofReal_mul h.ellipticity.upper_nonneg]
    exact (ENNReal.ofReal_lt_ofReal_iff (div_pos (mul_pos hs h.ellipticity.lower_pos)
      (by norm_num))).mpr hv
  exact (he z w).trans (Geometry.Metric.riemannianEDistOf_restrictOpen_eq_of_ball_subset
    g U o c hball (F z) (F w) (hin z hz) (hin w hw))

end DifferentialGeometry.HarmonicRadius
