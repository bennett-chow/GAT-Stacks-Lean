/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.LocalGeometry.CompleteSmooth
import RicciFlow.Analysis.Sobolev.LocalGeometry.Dimension
import RicciFlow.Geometry.Integration.BallVolume

/-! # Scale-uniform geometric Sobolev input for evolving mean-value estimates -/
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Sobolev

/-- Uniform coefficient depends on curvature and horizon only through kappa H. -/
def uniformLocalSobolevCoefficient (n : ℕ) (kH : ℝ) : ℝ :=
  4 * coarseLocalSobolevConstant n *
    Real.exp (2 * coarseLocalSobolevConstant n * Real.sqrt kH)

theorem uniformLocalSobolevCoefficient_pos (n : ℕ) (kH : ℝ) :
    0 < uniformLocalSobolevCoefficient n kH := by
  unfold uniformLocalSobolevCoefficient
  have := coarseLocalSobolevConstant_pos n
  positivity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual geometric local Sobolev producer in the precise normalization
used by Moser iteration: tests on B(o,2r), denominator Vol(B(o,r)), and a
coefficient uniform for r^2<=H. Ricci is needed only on B(o,4r). -/
theorem local_sobolev_standard_scale
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) {κ r H₀ : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r)
    (hscale : r ^ 2 ≤ H₀) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (4 * r)) (-κ))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ riemannianBallOf g o (2 * r)) :
    let ν : ℝ := localSobolevDimension (Module.finrank ℝ E)
    (∫ x, |f x| ^ (2 * ν / (ν - 2)) ∂riemannianVolumeMeasure I M g) ^ ((ν - 2) / ν) ≤
      (uniformLocalSobolevCoefficient (Module.finrank ℝ E) (κ * H₀) * r ^ 2 /
        ((riemannianVolumeMeasure I M g).real (riemannianBallOf g o r)) ^ (2 / ν)) *
        ((∫ x, g.inner x (gradientFun g f x) (gradientFun g f x)
          ∂riemannianVolumeMeasure I M g) +
          (r ^ 2)⁻¹ * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g) := by
  dsimp only
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let d := localSobolevDimension (Module.finrank ℝ E)
  let C := coarseLocalSobolevConstant (Module.finrank ℝ E)
  have hC : 0 < C := coarseLocalSobolevConstant_pos _
  have hd := localSobolevDimension_bounds hn
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hs := complete_local_sobolev_smooth g hc hn hκ (by positivity : 0 < 2 * r) o
    (by simpa only [show 2 * (2 * r) = 4 * r by ring] using hRic) d hd.1 hd.2 hf hfc hfs
  have hV : 0 < μ.real (riemannianBallOf g o r) :=
    RicciFlow.Analysis.Parabolic.riemannian_ball_volume_pos_of_compact_enclosure
      g o hr le_rfl (hc.closedEBall_isCompact o r)
  have hvol : μ.real (riemannianBallOf g o r) ≤ μ.real (riemannianBallOf g o (2 * r)) :=
    ENNReal.toReal_mono (RicciFlow.Geometry.Integration.riemannianBall_volume_ne_top g hc o _)
      (measure_mono (riemannianBallOf_mono g o (by linarith : r ≤ 2 * r)))
  have hpow := Real.rpow_le_rpow hV.le hvol (by positivity : 0 ≤ 2 / (d : ℝ))
  have hkr : Real.sqrt κ * r ≤ Real.sqrt (κ * H₀) := by
    calc
      _ = Real.sqrt (κ * r ^ 2) := by rw [Real.sqrt_mul hκ, Real.sqrt_sq hr.le]
      _ ≤ _ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hscale hκ)
  have hexp : Real.exp (C * Real.sqrt κ * (2 * r)) ≤
      Real.exp (2 * C * Real.sqrt (κ * H₀)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hkr hC.le]
  have hcoef : C * Real.exp (C * Real.sqrt κ * (2 * r)) * (2 * r) ^ 2 /
      μ.real (riemannianBallOf g o (2 * r)) ^ (2 / (d : ℝ)) ≤
      uniformLocalSobolevCoefficient (Module.finrank ℝ E) (κ * H₀) * r ^ 2 /
        μ.real (riemannianBallOf g o r) ^ (2 / (d : ℝ)) := by
    apply (div_le_div_of_nonneg_left (by positivity)
      (Real.rpow_pos_of_pos hV _) hpow).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold uniformLocalSobolevCoefficient
    change C * Real.exp (C * Real.sqrt κ * (2 * r)) * (2 * r) ^ 2 ≤
      4 * C * Real.exp (2 * C * Real.sqrt (κ * H₀)) * r ^ 2
    nlinarith [mul_le_mul_of_nonneg_left hexp (mul_nonneg hC.le (sq_nonneg r))]
  have he : 0 ≤ ∫ x, normGradSqFun g f x ∂μ := integral_nonneg (normGradSqFun_nonneg g f)
  have hm : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg (f x)
  have hinv : ((2 * r)⁻¹) ^ 2 ≤ (r ^ 2)⁻¹ := by
    have hh := one_div_le_one_div_of_le (sq_pos_of_pos hr)
      (show r ^ 2 ≤ (2 * r) ^ 2 by nlinarith [sq_nonneg r])
    simpa only [one_div, inv_pow] using hh
  have hS := uniformLocalSobolevCoefficient_pos (Module.finrank ℝ E) (κ * H₀)
  exact hs.trans (mul_le_mul hcoef
    (add_le_add_right (mul_le_mul_of_nonneg_right hinv hm) _)
    (add_nonneg he (mul_nonneg (sq_nonneg _) hm)) (by positivity))

end RicciFlow.Analysis.Sobolev
