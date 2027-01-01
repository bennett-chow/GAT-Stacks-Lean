import RicciFlow.CheegerNaber2015.CodimensionTwo.Apex.MetricChartDistance
import RicciFlow.CheegerNaber2015.CodimensionTwo.EuclideanRegularity.TangentScale

/-! Quantitative Euclidean approximations inside a nearly isometric metric chart. -/
noncomputable section
open Manifold Metric Set
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
open Geometry.Riemannian
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

private theorem IsMetricBallChart.distortion_on_middle_ball {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [ConnectedSpace M] {g : SmoothRiemannianMetric (𝓡 n) M} {p : M}
    {r ε : ℝ} {φ : OpenPartialHomeomorph (Euc n) M}
    (h : IsMetricBallChart g p r (1 - ε) (1 + ε) φ) (hr : 0 < r)
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) {s : ℝ} (hs : 0 < s) (hsr : s ≤ r / 32) :
    letI := Manifold.metrizableSpace (𝓡 n) M
    letI := g.toPseudoMetricSpace
    HasOpenBallApproximation p (0 : Euc n) s (4 * ε * s) := by
  let := Manifold.metrizableSpace (𝓡 n) M
  let := g.toPseudoMetricSpace
  have hm : 0 < 1 - ε := by linarith
  have hL : 0 ≤ 1 + ε := by linarith
  have hed (a b : M) : riemannianEDistOf g a b = ENNReal.ofReal (dist a b) := by
    rw [← g.toPseudoMetricSpace_edist a b]; exact edist_dist a b
  have hf {a b : Euc n} (ha : a ∈ ball 0 r) (hb : b ∈ ball 0 r) :
      dist (φ a) (φ b) ≤ (1 + ε) * dist a b := by
    have H := h.edist_map_le ha hb
    rwa [hed, edist_dist, ← ENNReal.ofReal_mul hL,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL dist_nonneg)] at H
  have cap (a : Euc n) {R : ℝ} (hR : 0 < R) (hroom : ‖a‖ + R < r) {v : M}
      (hshort : dist (φ a) v < R * (1 - ε)) :
      v ∈ φ '' ball a R ∧ (1 - ε) * dist (φ.symm v) a ≤ dist (φ a) v := by
    have hy := (hed (φ a) v).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hR hm)).mpr hshort)
    obtain ⟨hmem, hd⟩ := h.capture a hR hroom hy
    rw [hed, edist_dist, ← ENNReal.ofReal_mul (inv_nonneg.mpr hm.le),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (inv_nonneg.mpr hm.le) dist_nonneg)] at hd
    exact ⟨hmem, (mul_le_mul_of_nonneg_left hd hm.le).trans_eq (mul_inv_cancel_left₀ hm.ne' _)⟩
  have hzero : (0 : Euc n) ∈ φ.source := h.source_eq ▸ mem_ball_self hr
  have hmiddle (x : ball p s) : φ.symm x.val ∈ ball 0 (r / 8) ∧ φ (φ.symm x.val) = x.val := by
    have hd : dist p x.val < s := (dist_comm p x.val) ▸ x.property
    have hshort : dist (φ 0) x.val < (r / 8) * (1 - ε) := by
      rw [h.center]; nlinarith only [hd, hsr, hr, mul_le_mul_of_nonneg_left hε1 hr.le]
    obtain ⟨⟨z, hz, he⟩, _⟩ := cap 0 (by positivity : 0 < r / 8) (by simp; linarith) hshort
    have hzs : z ∈ φ.source := h.source_eq ▸ ball_subset_ball (by linarith) hz
    rw [← he, φ.left_inv hzs]
    exact ⟨hz, rfl⟩
  let f (x : ball p s) := φ.symm x.val
  refine ⟨f, fun x hx => by dsimp [f]; rw [hx, ← h.center, φ.left_inv hzero], ?_, ?_⟩
  · intro x y
    obtain ⟨hx, hex⟩ := hmiddle x
    obtain ⟨hy, hey⟩ := hmiddle y
    have hd : dist x.val y.val < 2 * s := by
      have hxp : dist x.val p < s := x.property
      have hyp : dist p y.val < s := (dist_comm p y.val) ▸ y.property
      linarith [dist_triangle x.val p y.val]
    have hshort : dist (φ (f x)) y.val < (r / 4) * (1 - ε) := by
      dsimp [f]; rw [hex]; nlinarith only [hd, hsr, hr, mul_le_mul_of_nonneg_left hε1 hr.le]
    have hh := (cap (f x) (by positivity : 0 < r / 4)
      (by dsimp [f]; linarith [mem_ball_zero_iff.mp hx]) hshort).2
    change (1 - ε) * dist (f y) (f x) ≤ dist (φ (f x)) y.val at hh
    rw [dist_comm (f y), show φ (f x) = x.val from hex] at hh
    have hu := hf (ball_subset_ball (by linarith) hx) (ball_subset_ball (by linarith) hy)
    rw [hex, hey] at hu
    change dist x.val y.val ≤ (1 + ε) * dist (f x) (f y) at hu
    have hsmall : dist (f x) (f y) ≤ 4 * s := by
      nlinarith only [hh, hd, mul_le_mul_of_nonneg_right hε1 (dist_nonneg (x := f x) (y := f y))]
    apply abs_le.mpr
    change -(4 * ε * s) ≤ dist (f x) (f y) - dist x.val y.val ∧
      dist (f x) (f y) - dist x.val y.val ≤ 4 * ε * s
    constructor <;> nlinarith only [hu, hh, mul_le_mul_of_nonneg_left hsmall hε.le]
  · intro z hz
    have hz' : ‖z‖ < s - 4 * ε * s := mem_ball_zero_iff.mp hz
    have hzsmall : ‖z‖ < s := by nlinarith only [hz', mul_pos hε hs]
    have hzr : z ∈ ball 0 r := mem_ball_zero_iff.mpr (by linarith)
    have hmetric := hf hzr (mem_ball_self hr)
    rw [h.center, dist_zero_right] at hmetric
    have hzin : φ z ∈ ball p s := by
      change dist (φ z) p < s
      nlinarith only [hmetric, hz', mul_le_mul_of_nonneg_left hzsmall.le hε.le, mul_pos hε hs]
    exact ⟨⟨φ z, hzin⟩, by dsimp [f]; rw [φ.left_inv (h.source_eq ▸ hzr), dist_self]; positivity⟩

/-- A fixed genuine elliptic harmonic chart radius gives approximations of arbitrarily
small relative error, uniformly at every sufficiently small observation radius. -/
theorem exists_uniform_euclidean_approximation_scale (n : ℕ) {r ε : ℝ} (hr : 0 < r)
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ a > 0, ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (p : M), HasEllipticChart g (1 / 2) 2 p r →
      ∀ s > 0, s ≤ a →
      letI := Manifold.metrizableSpace (𝓡 n) M
      letI := g.toPseudoMetricSpace
      HasOpenBallApproximation p (0 : Euc n) s (4 * ε * s) := by
  obtain ⟨ρ, hρ, _, hgood⟩ := exists_uniform_near_isometric_chart_radius n hr hε hε1
  refine ⟨ρ / 32, by positivity, ?_⟩
  intro M _ _ _ _ _ _ g p H s hs hsr
  obtain ⟨φ, hφ⟩ := hgood g p H
  exact hφ.distortion_on_middle_ball hρ hε hε1 hs hsr

end DifferentialGeometry.HarmonicRadius
