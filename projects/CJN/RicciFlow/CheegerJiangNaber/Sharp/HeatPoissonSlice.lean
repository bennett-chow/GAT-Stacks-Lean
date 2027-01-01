/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.NormalizedHeatSlice
import RicciFlow.CheegerJiangNaber.Sharp.PoissonFullAverage
import RicciFlow.Geometry.Comparison.RealBallAverages

/-! Entropy-budget selection followed by an actual constant-Laplacian correction. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ProbabilityTheory
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Integral.Measure Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Analysis.Parabolic.TensorSpectral Integral.L2
  Analysis.Sobolev.IntrinsicLp
open RicciFlow.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- One selected heat time and one actual Poisson correction satisfy the exact
PDE, normalized scalar/gradient error bounds and full shifted energy control.
Heat, noncollapse, domain, curvature scale and exterior-anchor inputs remain explicit. -/
theorem EntropyCutoff.exists_heatPoisson_fullEnergy [BoundarylessManifold I M]
    {p : M} {δ Ccut C : ℝ} (A : EntropyCutoff g p δ Ccut) (K : PositiveHeatKernel g)
    (hg : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E)
    (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    {t v η : ℝ} (ht : 0 < t) (hv : 0 < v) (x : M)
    (hscale : ∀ s ∈ Icc t (2 * t), δ * (12 * Real.sqrt s) ≤ 1)
    (hinner : ∀ s ∈ Icc t (2 * t),
      riemannianBallOf g x (12 * Real.sqrt s) ⊆ riemannianBallOf g p δ⁻¹)
    (hlog : ∀ s ∈ Icc t (2 * t), ∀ y ∈ riemannianBallOf g x (12 * Real.sqrt s),
      GaussianLogBoundsAt g (Module.finrank ℝ E) K.density C s x y)
    (hvol : ∀ s ∈ Icc t (2 * t), v * s ^ ((Module.finrank ℝ E : ℝ) / 2) ≤
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g x (12 * Real.sqrt s)))
    (hanchor : ∀ s ∈ Icc t (2 * t), ∃ y : M,
      8 * Real.sqrt s ≤ (riemannianEDistOf g x y).toReal)
    (hbudget : (∫ s in t..2 * t, 2 * s *
      localizedCorrectedDissipation g (Module.finrank ℝ E) K.density A.value δ s x) ≤ η) :
    let μ := riemannianVolumeMeasure I M g
    let n := Module.finrank ℝ E
    let CE := 16 / (gaussianLowerCoefficient n C 12 * v)
    let CV := Real.exp ((n - 1 : ℕ) : ℝ) * 3 ^ n
    ∃ s ∈ Icc t (2 * t),
      let f := normalizedHeatPotential g n K.density s x
      let Ω := riemannianBallOf g x (4 * Real.sqrt s)
      ∃ (u : scalarH10 g Ω) (h : M → ℝ),
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h Ω ∧
        (fun y => h y - f y) =ᵐ[μ] tensorH1ScalarLpNoncompact g u ∧
        (∀ y ∈ Ω, laplacian (Geometry.Connection.LeviCivita g) g h y = 2 * (n : ℝ)) ∧
        IntegrableOn (normGradSqFun g (fun y => h y - f y)) Ω μ ∧
        Integrable (fun y => (h y - f y) ^ 2) μ ∧
        (∫ y, normGradSqFun g (fun z => h z - f z) y ∂μ[|Ω]) ≤
          (16 * n * dirichletPoincareConstant n * CV * CE) * s * η ∧
        (∫ y, (h y - f y) ^ 2 ∂μ[|Ω]) ≤
          (256 * n * dirichletPoincareConstant n ^ 2 * CV * CE) * s ^ 2 * η ∧
        (∫ y, squaredDistanceDefect g f y ^ 2 ∂μ[|Ω]) ≤
          (1024 * scalarDefectPoincareConstant n * (C + 72) * CE) * s ^ 2 * η ∧
        (∫ y, sharpPoissonEnergy g n δ h y
          ∂μ[|riemannianBallOf g x (2 * Real.sqrt s)]) ≤
            (poissonFullAverageConstant n * CV * CE) * η := by
  dsimp only
  have hscale₄ : ∀ s ∈ Icc t (2 * t), δ * (4 * Real.sqrt s) ≤ 1 := by
    intro s hs
    have hnonneg := mul_nonneg hδ (Real.sqrt_nonneg s)
    nlinarith only [hscale s hs, hnonneg]
  obtain ⟨s, hs, hf, hE, hq⟩ := A.exists_normalizedHeatPotential_estimates K hg hn hδ hC
    hRic ht hv x hscale₄ hinner hlog hvol hbudget
  have hs0 : 0 < s := ht.trans_le hs.1
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
  let f := normalizedHeatPotential g (Module.finrank ℝ E) K.density s x
  let μ := riemannianVolumeMeasure I M g
  let n := Module.finrank ℝ E
  let CE := 16 / (gaussianLowerCoefficient n C 12 * v)
  let CV := Real.exp ((n - 1 : ℕ) : ℝ) * 3 ^ n
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hEi : IntegrableOn (sharpPoissonEnergy g n δ f)
      (riemannianBallOf g x (12 * Real.sqrt s)) μ :=
    (continuous_correctedHessianEnergy g 2 (((n : ℝ) - 1) * δ ^ 2) hf).continuousOn
      |>.integrableOn_compact (hg.closedEBall_isCompact x (12 * Real.sqrt s))
      |>.mono_set (by
        intro y hy
        exact (show riemannianEDistOf g x y < ENNReal.ofReal (12 * Real.sqrt s) from hy).le)
  have havg := real_ball_average_le_of_curvature_scale g hg hδ hRic x
    (by positivity : 0 < 4 * Real.sqrt s) (by linarith : 4 * Real.sqrt s ≤ 12 * Real.sqrt s)
    (hscale s hs) (sharpPoissonEnergy_nonneg g (by omega) δ hRic f) hEi
  have hratio : (12 * Real.sqrt s) / (4 * Real.sqrt s) = 3 := by
    field_simp
    norm_num
  rw [hratio] at havg
  have hE₄ : (∫ y, sharpPoissonEnergy g n δ f y
      ∂μ[|riemannianBallOf g x (4 * Real.sqrt s)]) ≤ (CV * CE) * η := by
    have hb := havg.trans (mul_le_mul_of_nonneg_left hE
      (show 0 ≤ CV by dsimp only [CV]; positivity))
    dsimp only [μ, n, f, CV, CE]
    convert hb using 1
    ring
  obtain ⟨y, hy⟩ := hanchor s hs
  obtain ⟨u, h, hhs, hhu, hheq, hgi, hhi, hge, hhe, _herr, hout⟩ :=
    exists_ball_poisson_correction_fullAverage g hg hn hδ
      (by positivity : 0 < 4 * Real.sqrt s)
      (by simpa only [show (3 : ℝ) * (4 * Real.sqrt s) = 12 * Real.sqrt s by ring]
        using hscale s hs) hRic x y (by convert hy using 1; ring) hf
  refine ⟨s, hs, u, h, hhs, hhu, hheq, hgi, hhi, ?_, ?_, hq, ?_⟩
  · have hb := hge.trans (mul_le_mul_of_nonneg_left hE₄ (by
      have hD := dirichletPoincareConstant_pos n
      positivity))
    dsimp only [μ, n, f, CV, CE] at hb
    convert hb using 1
    rw [mul_pow, Real.sq_sqrt hs0.le]
    ring
  · have hb := hhe.trans (mul_le_mul_of_nonneg_left hE₄ (by positivity))
    dsimp only [μ, n, f, CV, CE] at hb
    convert hb using 1
    rw [mul_pow, show Real.sqrt s ^ 4 = s ^ 2 by nlinarith [Real.sq_sqrt hs0.le]]
    ring
  · have hb := hout.trans (mul_le_mul_of_nonneg_left hE₄
      (poissonFullAverageConstant_pos (show 1 ≤ Module.finrank ℝ E by omega)).le)
    dsimp only [μ, n, f, CV, CE] at hb
    convert hb using 1
    · congr 3
      ring
    · ring

end CheegerJiangNaber
