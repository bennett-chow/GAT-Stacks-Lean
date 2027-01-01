import RicciFlow.CheegerNaber2015.HarmonicRadius.ChartDistance
import RicciFlow.CheegerNaber2015.HarmonicRadius.Ellipticity
import DifferentialGeometry.Geometry.Metric.Distance.Topology

/-! # Approximate opposite points from the genuine low-dimensional harmonic chart -/
noncomputable section
open Set Metric Manifold
open scoped ContDiff Manifold ENNReal
namespace DifferentialGeometry.HarmonicRadius
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (𝓡 n) M}
  {p : M} {r : ℝ} {φ : OpenPartialHomeomorph (Coordinates n) M}

omit [T2Space M] in
theorem IsChart.elliptic_of_dimension_le_three (h : IsChart g p r φ) (hn : n ≤ 3) :
    IsUniformlyEllipticOn g φ (ball 0 r) (99/100) (101/100) := by
  have hn' : (n : ℝ) ≤ 3 := by exact_mod_cast hn
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro z hz v
    have hh := quadratic_error_le_of_entrywise (g := g) (φ := φ) (z := z) (ε := 1 / 1000)
      (by norm_num) (h.entrywise_error hz) v
    nlinarith [(abs_le.mp hh).1, mul_le_mul_of_nonneg_right hn' (sq_nonneg ‖v‖)]
  · intro z hz v
    have hh := quadratic_error_le_of_entrywise (g := g) (φ := φ) (z := z) (ε := 1 / 1000)
      (by norm_num) (h.entrywise_error hz) v
    nlinarith [(abs_le.mp hh).2, mul_le_mul_of_nonneg_right hn' (sq_nonneg ‖v‖)]

/-- Reflection in the coordinate center gives a genuine point in the source manifold.
Both comparison inequalities concern the ambient Riemannian distances. -/
theorem IsChart.exists_approximate_opposite
    [ConnectedSpace M] [SigmaCompactSpace M] (h : IsChart g p r φ) (hn : n ≤ 3) :
    letI := Manifold.metrizableSpace (𝓡 n) M
    letI := g.toPseudoMetricSpace
    letI := MetricSpace.ofT0PseudoMetricSpace M
    ∀ x : M, dist x p ≤ r / 100 →
      ∃ y : M, dist y p ≤ (11/10) * dist x p ∧ (19/10) * dist x p ≤ dist x y := by
  let := Manifold.metrizableSpace (𝓡 n) M
  let := g.toPseudoMetricSpace
  let := MetricSpace.ofT0PseudoMetricSpace M
  let he := h.elliptic_of_dimension_le_three hn
  have hr := h.radius_pos
  have ed (u v : M) : riemannianEDistOf g u v = ENNReal.ofReal (dist u v) := edist_dist u v
  have upper {z w : Coordinates n} (hz : z ∈ ball 0 r) (hw : w ∈ ball 0 r) :
      dist (φ z) (φ w) ≤ (101/100) * dist z w := by
    have hh := h.edist_map_le he hz hw
    rw [ed, edist_dist, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 101/100)] at hh
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
  have lower {z w : Coordinates n} (hw : w ∈ ball 0 r) (hz : ‖z‖ + r / 2 < r)
      (hD : dist (φ z) (φ w) < r / 2 * (99/100)) :
      dist z w * (99/100) ≤ dist (φ z) (φ w) := by
    have hh := (h.mem_image_and_edist_symm_of_edist_lt he z (half_pos hr) hz
      (by rw [ed]; exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg |>.mpr hD)).2
    rw [φ.left_inv (h.source_subset hw), edist_dist, ed,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ (99/100)⁻¹)] at hh
    have H := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
    rw [dist_comm w z] at H
    linarith
  intro x hx
  have hx0 : riemannianEDistOf g (φ 0) x < ENNReal.ofReal (r / 2 * (99/100)) := by
    rw [ed, h.center, dist_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mpr (by linarith)
  obtain ⟨z, hz, rfl⟩ := (h.mem_image_and_edist_symm_of_edist_lt he 0 (half_pos hr)
    (by rw [norm_zero, zero_add]; linarith) hx0).1
  have hz' := mem_ball_zero_iff.mp hz
  have hzU := mem_ball_zero_iff.mpr (hz'.trans (half_lt_self hr))
  have hneg : -z ∈ ball 0 r :=
    mem_ball_zero_iff.mpr (by simpa only [norm_neg] using hz'.trans (half_lt_self hr))
  have h0 := mem_ball_self (x := (0 : Coordinates n)) hr
  have hcenter : dist (φ z) p ≤ 101/100 * ‖z‖ := by
    simpa only [dist_zero_right, h.center] using upper hzU h0
  have hcent : ‖z‖ * (99/100) ≤ dist (φ z) p := by
    simpa only [zero_add, dist_zero_left, h.center, dist_comm p (φ z)] using
      lower hzU (z := 0) (by simp only [norm_zero, zero_add]; linarith)
        (by rw [h.center, dist_comm]; linarith)
  have hn' : dist (φ (-z)) p ≤ 101/100 * ‖z‖ := by
    simpa only [dist_zero_right, norm_neg, h.center] using upper hneg h0
  have hzz : dist z (-z) = 2 * ‖z‖ := by rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ z,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hh := upper hzU hneg
  rw [hzz] at hh
  have hlow := lower hneg (z := z) (by linarith) (by linarith)
  rw [hzz] at hlow
  exact ⟨φ (-z), by linarith, by linarith⟩

end DifferentialGeometry.HarmonicRadius
