/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.PoincareUniform
import RicciFlow.Analysis.Elliptic.DirichletPoincare
import RicciFlow.Geometry.Comparison.MovingBallAverages
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.RiemannianDistancePoint

/-! Dimension-only scale bounds for genuine Dirichlet test Poincare inequalities. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace CheegerJiangNaber
open DifferentialGeometry Integral.Measure Geometry.Operator Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison

/-- A dimension-only exterior-anchor relative-volume coefficient. -/
def dirichletAnchorVolumeConstant (n : ℕ) : ℝ :=
  Real.exp (5 * ((n - 1 : ℕ) : ℝ)) * (10 : ℝ) ^ n

/-- A dimension-only Dirichlet Poincare coefficient; radius squared is separate. -/
def dirichletPoincareConstant (n : ℕ) : ℝ :=
  18 * (1 + dirichletAnchorVolumeConstant n) * scalarDefectPoincareConstant n

/-- The uniform Dirichlet coefficient is positive. -/
theorem dirichletPoincareConstant_pos (n : ℕ) : 0 < dirichletPoincareConstant n := by
  have hP := scalarDefectPoincareConstant_pos n
  unfold dirichletPoincareConstant dirichletAnchorVolumeConstant
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The exterior anchor ball has a uniform positive relative volume on the
curvature scale, derived from the actual moving-center Bishop-Gromov estimate. -/
theorem dirichlet_anchor_volume_ratio_le
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R) (hscale : δ * R ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (o z : M) (hz : riemannianEDistOf g o z = ENNReal.ofReal (2 * R)) :
    (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (3 * R)) /
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g z (R / 2)) ≤
        dirichletAnchorVolumeConstant (Module.finrank ℝ E) := by
  let n := Module.finrank ℝ E
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hN : 0 ≤ (n : ℝ) - 1 := by exact_mod_cast (Nat.zero_le (n - 1))
  have hA := riemannianBall_volume_ne_zero_ne_top g hg z (by positivity : 0 < R / 2)
  have hA0 := ENNReal.toReal_pos hA.1 hA.2
  have hz' : riemannianEDistOf g z o ≤ ENNReal.ofReal (2 * R) := by
    rw [riemannianEDistOf_comm, hz]
  have hm := moving_ball_volume_le_scaledRicci_power g hg hδ hRic z o
    (d := 2 * R) (r := R / 2) (R := 3 * R) (by positivity) (by positivity)
    (by positivity) hz' (by linarith)
  have hf : 0 ≤ Real.exp (δ * ((n : ℝ) - 1) * (2 * R + 3 * R)) *
      ((2 * R + 3 * R) / (R / 2)) ^ n := by positivity
  have hmR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA.2) hm
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hf] at hmR
  have hr : (2 * R + 3 * R) / (R / 2) = 10 := by field_simp; ring
  have hexp : δ * ((n : ℝ) - 1) * (2 * R + 3 * R) ≤ 5 * ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]
    have hh := mul_le_mul_of_nonneg_right hscale hN
    nlinarith only [hh]
  have hcoef : Real.exp (δ * ((n : ℝ) - 1) * (2 * R + 3 * R)) *
      ((2 * R + 3 * R) / (R / 2)) ^ n ≤ dirichletAnchorVolumeConstant n := by
    rw [hr]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp) (by positivity)
  apply (div_le_iff₀ hA0).mpr
  exact hmR.trans (mul_le_mul_of_nonneg_right hcoef measureReal_nonneg)

/-- The explicit anchored Poincare factor is uniformly quadratic in radius.
The larger comparison ball and the exterior zero region are retained exactly. -/
theorem anchoredPoincareFactor_le_dirichletConstant
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R) (hscale : δ * (3 * R) ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (o z : M) (hz : riemannianEDistOf g o z = ENNReal.ofReal (2 * R)) :
    anchoredPoincareFactor g o δ (3 * R) (riemannianBallOf g z (R / 2)) ≤
      dirichletPoincareConstant (Module.finrank ℝ E) * R ^ 2 := by
  let n := Module.finrank ℝ E
  let μ := riemannianVolumeMeasure I M g
  let B := riemannianBallOf g o (3 * R)
  let A := riemannianBallOf g z (R / 2)
  let W := riemannianBallOf g o (3 * (3 * R))
  let P := scalarDefectPoincareFactor n δ (3 * R)
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hP0 : 0 ≤ P := (scalarDefectPoincareFactor_pos n hδ (by positivity)).le
  have hW := riemannianBall_volume_ne_zero_ne_top g hg o (by positivity : 0 < 3 * (3 * R))
  have hW0 := ENNReal.toReal_pos hW.1 hW.2
  have hBW : μ.real B ≤ μ.real W := ENNReal.toReal_mono hW.2
    (measure_mono (riemannianBallOf_mono g o (by linarith : 3 * R ≤ 3 * (3 * R))))
  have hVP : μ.real B * P / μ.real W ≤ P := by
    apply (div_le_iff₀ hW0).mpr
    change μ.real B * P ≤ P * μ.real W
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hBW hP0
  have hscaleR : δ * R ≤ 1 := by nlinarith [mul_nonneg hδ hR.le]
  have hratio := dirichlet_anchor_volume_ratio_le g hg hδ hR hscaleR hRic o z hz
  have hD0 : 0 ≤ dirichletAnchorVolumeConstant n := by
    unfold dirichletAnchorVolumeConstant
    positivity
  have hP := scalarDefectPoincareFactor_le n hn hδ (by positivity : 0 < 3 * R) hscale
  change 2 * (1 + μ.real B / μ.real A) * (μ.real B * P / μ.real W) ≤ _
  calc
    _ ≤ 2 * (1 + dirichletAnchorVolumeConstant n) * P :=
      mul_le_mul (by linarith) hVP (by positivity) (by positivity)
    _ ≤ 2 * (1 + dirichletAnchorVolumeConstant n) *
        (scalarDefectPoincareConstant n * (3 * R) ^ 2) :=
      mul_le_mul_of_nonneg_left hP (by positivity)
    _ = _ := by unfold dirichletPoincareConstant; ring

end CheegerJiangNaber
