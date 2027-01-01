import RicciFlow.CheegerNaber2015.CodimensionTwo.Apex.MetricChartDistance
import DifferentialGeometry.Geometry.Metric.Distance.Topology

/-! Quantitative radial reflection at centers with positive uniformly elliptic harmonic radius. -/

noncomputable section
open Manifold Set Metric
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.HarmonicRadius

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric (𝓡 n) M} {x : M} {ρ ε : ℝ}

private theorem IsMetricBallChart.exists_reflection {φ : OpenPartialHomeomorph (Coordinates n) M}
    (h : IsMetricBallChart g x ρ (1 - ε / 10) (1 + ε / 10) φ)
    (hρ : 0 < ρ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    ∀ z ∈ ball x (ρ / 64), ∃ y : M, dist x y ≤ (1 + ε) * dist x z ∧
      (2 - ε) * dist x z ≤ dist z y := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let m := 1 - ε / 10
  let L := 1 + ε / 10
  have hm : 1 / 2 ≤ m := by dsimp [m]; linarith
  have hm0 : 0 < m := by linarith
  have hL : L ≤ 2 := by dsimp [L]; linarith
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hed (a b : M) : riemannianEDistOf g a b = ENNReal.ofReal (dist a b) := by
    rw [← g.toPseudoMetricSpace_edist a b]
    exact edist_dist a b
  have hfor {a b : Coordinates n} (ha : a ∈ ball 0 ρ) (hb : b ∈ ball 0 ρ) :
      dist (φ a) (φ b) ≤ L * dist a b := by
    have hh := h.edist_map_le ha hb
    rwa [hed, edist_dist, ← ENNReal.ofReal_mul hL0.le,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL0.le dist_nonneg)] at hh
  have hcap (a : Coordinates n) {R : ℝ} (hR : 0 < R) (hroom : ‖a‖ + R < ρ) {v : M}
      (hshort : dist (φ a) v < R * m) :
      v ∈ φ '' ball a R ∧ m * dist (φ.symm v) a ≤ dist (φ a) v := by
    have hy := (hed (φ a) v).trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (mul_pos hR hm0)).mpr hshort)
    obtain ⟨hmemb, hd⟩ := h.capture a hR hroom hy
    refine ⟨hmemb, ?_⟩
    rw [hed, edist_dist, ← ENNReal.ofReal_mul (inv_nonneg.mpr hm0.le),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (inv_nonneg.mpr hm0.le) dist_nonneg)] at hd
    calc
      _ ≤ m * (m⁻¹ * dist (φ a) v) := mul_le_mul_of_nonneg_left hd hm0.le
      _ = _ := mul_inv_cancel_left₀ hm0.ne' _
  intro z hz
  have hzmin : dist x z < ρ / 64 := by simpa only [mem_ball, dist_comm z x] using hz
  have hshort : dist (φ 0) z < (ρ / 8) * m := by
    rw [h.center]
    nlinarith only [hzmin, mul_le_mul_of_nonneg_left hm hρ.le, hρ]
  obtain ⟨⟨b, hb, rfl⟩, hlow⟩ := hcap 0 (show 0 < ρ / 8 by positivity) (by simpa using
    (show ρ / 8 < ρ by linarith)) hshort
  have hb' := mem_ball_zero_iff.mp hb
  have hbρ : b ∈ ball 0 ρ := mem_ball_zero_iff.mpr (by linarith)
  have hnρ : -b ∈ ball 0 ρ := mem_ball_zero_iff.mpr (by rw [norm_neg]; linarith)
  rw [φ.left_inv (h.source_eq ▸ hbρ), dist_zero_right, h.center] at hlow
  have hzup := hfor (mem_ball_self hρ) hbρ
  have hyup := hfor (mem_ball_self hρ) hnρ
  rw [h.center, dist_zero_left] at hzup hyup
  rw [norm_neg] at hyup
  have hnorm : dist b (-b) = 2 * ‖b‖ := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ b, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hpair := hfor hbρ hnρ
  rw [hnorm] at hpair
  have hbsmall : ‖b‖ < ρ / 32 := by
    nlinarith only [hlow, hzmin, mul_le_mul_of_nonneg_right hm (norm_nonneg b)]
  have hpairshort : dist (φ b) (φ (-b)) < (ρ / 2) * m := by
    nlinarith only [hpair, hbsmall, mul_le_mul_of_nonneg_right hL (norm_nonneg b),
      mul_le_mul_of_nonneg_left hm hρ.le, hρ]
  have hpairlow := (hcap b (show 0 < ρ / 2 by positivity) (by linarith) hpairshort).2
  rw [φ.left_inv (h.source_eq ▸ hnρ), dist_comm (-b) b, hnorm] at hpairlow
  have hLbound : L ≤ (1 + ε) * m := by
    dsimp only [L, m]
    nlinarith only [hε, mul_nonneg hε.le (sub_nonneg.mpr hε1)]
  have hmbound : (2 - ε) * L ≤ 2 * m := by
    dsimp only [L, m]
    nlinarith only [sq_nonneg ε, hε]
  refine ⟨φ (-b), ?_, ?_⟩
  · nlinarith only [hyup, mul_le_mul_of_nonneg_right hLbound (norm_nonneg b),
      mul_le_mul_of_nonneg_left hlow (by linarith : 0 ≤ 1 + ε)]
  · nlinarith only [hpairlow, mul_le_mul_of_nonneg_left hzup (by linarith : 0 ≤ 2 - ε),
      mul_le_mul_of_nonneg_right hmbound (norm_nonneg b)]

universe u

/-- Every chart at a fixed elliptic harmonic scale yields arbitrarily accurate
approximate radial continuations on a uniformly smaller intrinsic ball. -/
theorem exists_uniform_reflection_radius (n : ℕ) {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (x : M), HasEllipticChart g (1 / 2) 2 x r →
      letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
      letI : PseudoMetricSpace M := g.toPseudoMetricSpace
      ∀ z ∈ ball x R, ∃ y : M, dist x y ≤ (1 + ε) * dist x z ∧
        (2 - ε) * dist x z ≤ dist z y := by
  obtain ⟨ρ, hρ, _, hchart⟩ := exists_uniform_near_isometric_chart_radius.{u} n hr
    (show 0 < ε / 10 by positivity) (by linarith)
  exact ⟨ρ / 64, by positivity, fun {M} _ _ _ _ _ _ g x H => by
    obtain ⟨φ, hφ⟩ := hchart g x H
    exact hφ.exists_reflection hρ hε hε1⟩

end DifferentialGeometry.HarmonicRadius
