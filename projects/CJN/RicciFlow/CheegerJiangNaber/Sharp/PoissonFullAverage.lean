/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.PoissonFullEnergy
import RicciFlow.Geometry.Comparison.BallVolumeRatioBounds
import RicciFlow.MeasureTheory.IntegralAverageTransfer

/-! Dimension-only normalized full-energy bounds for the constructed Poisson correction. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ProbabilityTheory
namespace CheegerJiangNaber
open DifferentialGeometry Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure
  Analysis.Sobolev.IntrinsicLp Geometry.Operator Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison

/-- The actual half-ball volume loss is included in the output coefficient. -/
def poissonFullAverageConstant (n : ℕ) : ℝ :=
  (Real.exp ((n - 1 : ℕ) : ℝ) * 2 ^ n) * poissonFullEnergyConstant n

/-- The normalized full-energy coefficient is positive. -/
theorem poissonFullAverageConstant_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < poissonFullAverageConstant n := by
  have hC := poissonFullEnergyConstant_pos hn
  unfold poissonFullAverageConstant
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- One actual correction satisfies all normalized error and full output-energy
bounds. The half-ball output uses a proved dimension-only volume comparison. -/
theorem exists_ball_poisson_correction_fullAverage [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R)
    (hscale : δ * (3 * R) ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (o y : M) (hy : 2 * R ≤ (riemannianEDistOf g o y).toReal)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    let μ := riemannianVolumeMeasure I M g
    let Ω := riemannianBallOf g o R
    let A := riemannianBallOf g o (R / 2)
    let n := Module.finrank ℝ E
    ∃ (u : scalarH10 g Ω) (h : M → ℝ),
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h Ω ∧
      (fun x => h x - f x) =ᵐ[μ] tensorH1ScalarLpNoncompact g u ∧
      (∀ x ∈ Ω, laplacian (Geometry.Connection.LeviCivita g) g h x = 2 * (n : ℝ)) ∧
      IntegrableOn (normGradSqFun g (fun x => h x - f x)) Ω μ ∧
      Integrable (fun x => (h x - f x) ^ 2) μ ∧
      (∫ x, normGradSqFun g (fun z => h z - f z) x ∂μ[|Ω]) ≤
        (n * dirichletPoincareConstant n * R ^ 2) * ∫ x, sharpPoissonEnergy g n δ f x ∂μ[|Ω] ∧
      (∫ x, (h x - f x) ^ 2 ∂μ[|Ω]) ≤
        (n * dirichletPoincareConstant n ^ 2 * R ^ 4) *
          ∫ x, sharpPoissonEnergy g n δ f x ∂μ[|Ω] ∧
      (∫ x, sharpScalarEnergy g n δ (fun z => h z - f z) x ∂μ[|A]) ≤
        ((Real.exp ((n - 1 : ℕ) : ℝ) * 2 ^ n) * poissonErrorEnergyConstant n) *
          ∫ x, sharpPoissonEnergy g n δ f x ∂μ[|Ω] ∧
      (∫ x, sharpPoissonEnergy g n δ h x ∂μ[|A]) ≤
        poissonFullAverageConstant n * ∫ x, sharpPoissonEnergy g n δ f x ∂μ[|Ω] := by
  let μ := riemannianVolumeMeasure I M g
  let Ω := riemannianBallOf g o R
  let A := riemannianBallOf g o (R / 2)
  let n := Module.finrank ℝ E
  obtain ⟨u, h, hhs, hhu, hheq, hgi, hhi, hge, hhe, herror, hout⟩ :=
    exists_ball_poisson_correction_fullEnergy g hg hn hδ hR hscale hRic o y hy hf
  have hscale₁ : δ * R ≤ 1 := by nlinarith [mul_nonneg hδ hR.le]
  have hvol := ball_volume_ratio_le_of_curvature_scale g hg hδ hRic o
    (by positivity : 0 < R / 2) (by linarith : R / 2 ≤ R) hscale₁
  have hratio : R / (R / 2) = 2 := by field_simp
  rw [hratio] at hvol
  have hm := riemannianBall_volume_ne_zero_ne_top g hg o hR
  have hM0 : 0 < μ.real Ω := ENNReal.toReal_pos hm.1 hm.2
  have hinput0 : 0 ≤ ∫ x in Ω, sharpPoissonEnergy g n δ f x ∂μ :=
    integral_nonneg (sharpPoissonEnergy_nonneg g (by omega) δ hRic f)
  refine ⟨u, h, hhs, hhu, hheq, hgi, hhi, ?_, ?_, ?_, ?_⟩
  · have hb := mul_le_mul_of_nonneg_left hge
      (inv_nonneg.mpr (show 0 ≤ μ.real Ω from measureReal_nonneg))
    simp only [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    dsimp only [μ, Ω, Measure.real] at hb
    convert hb using 1
    ring
  · have hb := mul_le_mul_of_nonneg_left hhe
      (inv_nonneg.mpr (show 0 ≤ μ.real Ω from measureReal_nonneg))
    simp only [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    dsimp only [μ, Ω, Measure.real] at hb
    convert hb using 1
    ring
  · exact ProbabilityTheory.integral_cond_le_of_integral_le_of_volume_ratio hM0
      (poissonErrorEnergyConstant_pos (show 1 ≤ n by dsimp only [n]; omega)).le
      hinput0 hvol herror
  · exact ProbabilityTheory.integral_cond_le_of_integral_le_of_volume_ratio hM0
      (poissonFullEnergyConstant_pos (show 1 ≤ n by dsimp only [n]; omega)).le
      hinput0 hvol hout

end CheegerJiangNaber
