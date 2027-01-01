/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.LocalRicciPowerVolumeRatio

/-! Original-ball mass compared with its half-ball under local Ricci control. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original radius-two mass is bounded by a dimension-only multiple of
the actual half-ball mass; no absolute noncollapsing hypothesis is used. -/
theorem riemannianBall_two_mass_le_half_mass
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 0 < Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ))) :
    (riemannianVolumeMeasure I M g).real (riemannianBallOf g o 2) ≤
      (Real.exp (2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) * 4 ^ Module.finrank ℝ E) *
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (1 / 2)) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let n := Module.finrank ℝ E
  let μ := riemannianVolumeMeasure I M g
  have hRic' : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (((n - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
    simpa only [n, one_pow, mul_neg, mul_one] using! hRic
  have hr := hyperbolicRadialVolume_ratio_le_power (n - 1)
    (by norm_num : (0 : ℝ) ≤ 1) (r := 1 / 2) (s := 2) (by norm_num) (by norm_num)
  have hn' : n - 1 + 1 = n := by dsimp only [n]; omega
  rw [hn'] at hr
  have hc : hyperbolicRadialVolume 1 (n - 1) 2 / hyperbolicRadialVolume 1 (n - 1) (1 / 2) ≤
      Real.exp (2 * ((n - 1 : ℕ) : ℝ)) * 4 ^ n := by
    convert hr using 1
    norm_num
    ring
  have hm := (riemannianBallOf_volume_le_hyperbolic_ratio g hg o
    (by norm_num : (0 : ℝ) ≤ 1) (r := 1 / 2) (R := 2) (by norm_num) (by norm_num) hRic').trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hc) le_rfl)
  have hhalf := riemannianBall_volume_ne_zero_ne_top g hg o (by norm_num : (0 : ℝ) < 1 / 2)
  have hfin : ENNReal.ofReal (Real.exp (2 * ((n - 1 : ℕ) : ℝ)) * 4 ^ n) *
      μ (riemannianBallOf g o (1 / 2)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hhalf.2
  have hh := ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hfin hm) hfin |>.mpr hm
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity :
    0 ≤ Real.exp (2 * ((n - 1 : ℕ) : ℝ)) * 4 ^ n)] using! hh
end DifferentialGeometry
