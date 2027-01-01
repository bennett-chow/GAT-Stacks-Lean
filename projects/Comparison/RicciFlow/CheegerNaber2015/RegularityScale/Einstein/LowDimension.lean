/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Einstein.Tube
import RicciFlow.CheegerNaber2015.RegularityScale.SectionSeven.LowDimension

/-! # Unconditional curvature-radius tubes in dimensions at most three -/

noncomputable section
open Set Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry
open Geometry.Curvature Geometry.Riemannian Tensor0SBundle Integral.Measure HarmonicRadius

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M]

theorem regularityScale_ge_of_dim_le_three (hn : n ≤ 3)
    (g : SmoothRiemannianMetric (𝓡 n) M)
    (hRic : ∀ y, Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ (n : ℝ) - 1) (x : M) :
    1 / 12 ≤ regularityScale g x := by
  apply (le_regularityScale_iff g x (by norm_num : 0 < (1 : ℝ) / 12)).mpr
  refine ⟨by norm_num, fun y _ => ?_⟩
  exact (riemannCurvatureNorm_le_of_dim_le_three hn g y (hRic y)).trans (by norm_num)

variable [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Under the two-sided Ricci hypothesis alone, the (1.10) tube vanishes below 1/12.
The estimate consequently holds for every nonnegative power, including the endpoint four. -/
theorem volume_regularityScale_tube_of_dim_le_three (hn : 0 < n) (hd : n ≤ 3)
    (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g)
    (hRic : ∀ y, Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ (n : ℝ) - 1)
    (p : M) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (hr1 : r ≤ 1) :
    riemannianVolumeMeasure (𝓡 n) M g (riemannianTube g r
      (riemannianBallOf g p 1 ∩ {x | regularityScale g x ≤ r})) ≤
      ENNReal.ofReal (radiusTwoVolumeUpper n * (12 : ℝ) ^ s) * ENNReal.ofReal (r ^ s) := by
  by_cases hsmall : r < 1 / 12
  · have hempty : riemannianTube g r (riemannianBallOf g p 1 ∩ {x | regularityScale g x ≤ r}) =
        ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro y ⟨x, ⟨_, hx⟩, _⟩
      exact (not_lt_of_ge ((regularityScale_ge_of_dim_le_three hd g hRic x).trans hx)) hsmall
    simp [hempty]
  have hsub : riemannianTube g r (riemannianBallOf g p 1 ∩ {x | regularityScale g x ≤ r}) ⊆
      riemannianTube g 1 (riemannianBallOf g p 1) := by
    rintro y ⟨x, ⟨hx, _⟩, hy⟩
    exact ⟨x, hx, hy.trans_le (ENNReal.ofReal_le_ofReal hr1)⟩
  apply ((measure_mono hsub).trans (volume_unitTube_unitBall_le hn g hg p hRic)).trans
  rw [ENNReal.ofReal_mul' (Real.rpow_nonneg (by norm_num : 0 ≤ (12 : ℝ)) _), mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : 0 ≤ (12 : ℝ)) _),
    ← Real.mul_rpow (by norm_num : 0 ≤ (12 : ℝ)) hr.le]
  apply le_mul_of_one_le_right'
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by linarith : 1 ≤ 12 * r) hs)

end DifferentialGeometry
