/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.CurveEnergy.CompactBall
import DifferentialGeometry.Geometry.Metric.Completeness

/-! # Local metric midpoint from an actual minimizing curve -/
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Geometry.Metric
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Two points at distance less than r have an actual common point in both
open radius-r/2 balls. Only the component containing the points is used. -/
theorem exists_common_half_ball_point
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g)
    (p q : M) {r : ℝ} (hpq : q ∈ riemannianBallOf g p r) :
    ∃ m : M, m ∈ riemannianBallOf g p (r / 2) ∧
      m ∈ riemannianBallOf g q (r / 2) := by
  obtain ⟨γ, hγ, hzero, hone, _, hspeed⟩ :=
    exists_contMDiff_minimizer_in_riemannianClosedBall g p q hpq
      (hc.closedEBall_isCompact p r)
  have hd : (riemannianEDistOf g p q).toReal < r := ENNReal.toReal_lt_of_lt_ofReal hpq
  have hr : 0 < r := ENNReal.toReal_nonneg.trans_lt hd
  have hlen {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
      metricPathELength g γ a b =
        ENNReal.ofReal ((riemannianEDistOf g p q).toReal * (b - a)) := by
    rw [metricPathELength_eq]
    have heq : (∫⁻ t in Ioo a b, ENNReal.ofReal (Real.sqrt
        (g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)
          (mfderiv 𝓘(ℝ, ℝ) I γ t 1)))) =
        ∫⁻ _t in Ioo a b, ENNReal.ofReal (riemannianEDistOf g p q).toReal := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro t ht
      dsimp only
      rw [hspeed t ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩,
        Real.sqrt_sq ENNReal.toReal_nonneg]
    rw [heq, setLIntegral_const, Real.volume_Ioo,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  have hleft := edistOf_le_metricPathELength g (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (hγ.of_le (by simp)).contMDiffOn
  have hright := edistOf_le_metricPathELength g (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (hγ.of_le (by simp)).contMDiffOn
  rw [hzero, hlen (by norm_num) (by norm_num)] at hleft
  rw [hone, hlen (by norm_num) (by norm_num)] at hright
  refine ⟨γ (1 / 2), ?_, ?_⟩
  · exact hleft.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < r / 2)).mpr
      (by linarith))
  · change riemannianEDistOf g q (γ (1 / 2)) < ENNReal.ofReal (r / 2)
    rw [riemannianEDistOf_comm]
    exact hright.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < r / 2)).mpr
      (by linarith))

end RicciFlow.Geometry.Metric
