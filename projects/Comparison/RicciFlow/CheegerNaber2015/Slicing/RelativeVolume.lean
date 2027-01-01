/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.ShiftedBallComparison
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.HyperbolicDimension

/-! Relative volume growth for (4.14), without a noncollapsing assumption. -/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Riemannian Integral.Measure Geometry.Riemannian.VolumeComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

universe u

/-- At every center in the unit ball, the Riemannian volume at radius r bounds
r^n times the original reference volume from below, with a dimensional factor.
The comparison uses a Ricci bound only on the original radius-three ball. -/
theorem exists_pos_slicing_relative_volume_bound (hn : 2 ≤ Module.finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric I M) (_ : RiemannianMetricComplete g) (p : M)
      (_ : ricciBoundedBelowOn g (riemannianBallOf g p 3) (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
      {x : M} (_ : x ∈ riemannianBallOf g p 1) {r : ℝ}, 0 < r → r ≤ 1 →
      ENNReal.ofReal (r ^ Module.finrank ℝ E) *
        riemannianVolumeMeasure I M g (riemannianBallOf g p (3 / 2)) ≤
        ENNReal.ofReal C * riemannianVolumeMeasure I M g (riemannianBallOf g x r) := by
  let n := Module.finrank ℝ E
  let d := n - 1
  have hdn : d + 1 = n := by dsimp [d, n]; omega
  let V := hyperbolicRadialVolume 1 d
  let A := V (3 / 2) / V 1
  have hA : 0 < A := div_pos (hyperbolicRadialVolume_pos (by norm_num) (by norm_num))
    (hyperbolicRadialVolume_pos (by norm_num) (by norm_num))
  let C := A * Real.exp (1 * (d : ℝ) * 2) * 2 ^ n
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic x hx r hr hr1
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure I M g
  have hx' : x ∈ riemannianClosedBallOf g p 1 :=
    (show riemannianEDistOf g p x < ENNReal.ofReal 1 from hx).le
  have hric' : ricciBoundedBelowOn g (riemannianBallOf g p (max (3 / 2) (3 * 1)))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
    norm_num
    exact hRic
  have hvol := riemannianBall_volume_le_shifted_hyperbolic_ratio g hg p (by norm_num : 0 ≤ (1 : ℝ))
    (by norm_num : 0 < (1 : ℝ)) (by norm_num : (1 : ℝ) ≤ 3 / 2) hr (by linarith) hric' hx'
  change μ (riemannianBallOf g p (3 / 2)) ≤
    ENNReal.ofReal (A * (V (2 * 1) / V r)) * μ (riemannianBallOf g x r) at hvol
  rw [mul_one] at hvol
  have hmod := hyperbolicRadialVolume_ratio_le_power d (by norm_num : 0 ≤ (1 : ℝ)) hr
    (by linarith : r ≤ 2)
  have hcoef : r ^ n * (A * (V 2 / V r)) ≤ C := by
    rw [hdn] at hmod
    calc
      _ ≤ r ^ n * (A * (Real.exp (1 * (d : ℝ) * 2) * (2 / r) ^ n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmod hA.le) (pow_nonneg hr.le _)
      _ = C := by
        dsimp [C]
        rw [div_pow]
        field_simp
  apply (mul_le_mul' le_rfl hvol).trans
  rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.le n)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef) le_rfl

end DifferentialGeometry
