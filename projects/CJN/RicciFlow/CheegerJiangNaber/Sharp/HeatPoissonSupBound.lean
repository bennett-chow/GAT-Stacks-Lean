/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.PoissonSupBound
import RicciFlow.CheegerJiangNaber.Sharp.HeatPoissonEstimates

/-! The selected-time heat-Poisson witness with a uniformly small correction.
The normalized heat-potential comparison with squared distance remains open. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ProbabilityTheory
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison Integral.Measure
  Analysis.Parabolic.TensorSpectral Integral.L2 Analysis.Sobolev.IntrinsicLp
open RicciFlow.Analysis.Elliptic RicciFlow.Analysis.Estimates
open RicciFlow.Geometry.Operator

/-- A dimensionless entropy budget ensuring a uniformly small Poisson correction.
Its inputs are numerical and are fixed before the manifold, center and scale. -/
def heatPoissonCorrectionThreshold (n : ℕ) (C v ε : ℝ) : ℝ :=
  let CE := 16 / (gaussianLowerCoefficient n C 12 * v)
  let CV := Real.exp ((n - 1 : ℕ) : ℝ) * 3 ^ n
  let CG := 16 * n * dirichletPoincareConstant n * CV * CE
  let CW := 256 * n * dirichletPoincareConstant n ^ 2 * CV * CE
  let F0 := 16 * (C + 8)
  let CH3 := 2 * interiorPoissonGradientBound n * (F0 + CG)
  localL2SupThreshold n (Real.sqrt (2 * (CH3 + F0))) ε / CW

/-- Positivity of the uniform-correction budget in positive dimension. -/
theorem heatPoissonCorrectionThreshold_pos {n : ℕ} (hn : 1 ≤ n)
    (C : ℝ) {v ε : ℝ} (hv : 0 < v) (hε : 0 < ε) :
    0 < heatPoissonCorrectionThreshold n C v ε := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hCE := div_pos (by norm_num : (0 : ℝ) < 16)
    (mul_pos (gaussianLowerCoefficient_pos n C 12) hv)
  have hP := dirichletPoincareConstant_pos n
  unfold heatPoissonCorrectionThreshold
  exact div_pos (localL2SupThreshold_pos n (Real.sqrt_nonneg _) hε) (by positivity)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
  {g : SmoothRiemannianMetric I M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The existing selected-time heat-Poisson construction also has a uniformly
small correction. Its exact PDE, Sobolev witness, full energy, gradient and
scalar-defect estimates are retained for that same potential. The normalized
heat-potential comparison with squared distance remains a separate obligation. -/
theorem EntropyCutoff.exists_heatPoisson_uniformCorrection [BoundarylessManifold I M]
    {p : M} {δ Ccut C : ℝ} (A : EntropyCutoff g p δ Ccut) (K : PositiveHeatKernel g)
    (hg : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E)
    (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    {t v η ε : ℝ} (ht : 0 < t) (hv : 0 < v) (hε : 0 < ε) (x : M)
    (hscale : ∀ s ∈ Icc t (2 * t), δ * (12 * Real.sqrt s) ≤ 1)
    (hinner : ∀ s ∈ Icc t (2 * t),
      riemannianBallOf g x (12 * Real.sqrt s) ⊆ riemannianBallOf g p δ⁻¹)
    (hlog : ∀ s ∈ Icc t (2 * t), ∀ y ∈ riemannianBallOf g x (12 * Real.sqrt s),
      GaussianLogBoundsAt g (Module.finrank ℝ E) K.density C s x y)
    (hvol : ∀ s ∈ Icc t (2 * t), v * s ^ ((Module.finrank ℝ E : ℝ) / 2) ≤
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g x (12 * Real.sqrt s)))
    (hanchor : ∀ s ∈ Icc t (2 * t), ∃ y : M,
      8 * Real.sqrt s ≤ (riemannianEDistOf g x y).toReal)
    (hη : η ∈ Icc 0 1)
    (hsmall : η ≤ heatPoissonCorrectionThreshold (Module.finrank ℝ E) C v ε)
    (hbudget : (∫ s in t..2 * t, 2 * s *
      localizedCorrectedDissipation g (Module.finrank ℝ E) K.density A.value δ s x) ≤ η) :
    let μ := riemannianVolumeMeasure I M g
    let n := Module.finrank ℝ E
    let CE := 16 / (gaussianLowerCoefficient n C 12 * v)
    let CV := Real.exp ((n - 1 : ℕ) : ℝ) * 3 ^ n
    let CG := 16 * n * dirichletPoincareConstant n * CV * CE
    let CW := 256 * n * dirichletPoincareConstant n ^ 2 * CV * CE
    let CQ := 1024 * scalarDefectPoincareConstant n * (C + 72) * CE
    let F0 := 16 * (C + 8)
    let CH := 2 * constantPoissonGradientBound n * (F0 + CG)
    let CD := Real.exp ((n - 1 : ℕ) : ℝ) * 2 ^ n
    let CS := CD * (2 * CQ + 8 * (CH + F0) * CG + 64 * CW)
    ∃ s ∈ Icc t (2 * t),
      let f := normalizedHeatPotential g n K.density s x
      let Ω := riemannianBallOf g x (4 * Real.sqrt s)
      ∃ (u : scalarH10 g Ω) (h : M → ℝ),
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h Ω ∧
        (fun y => h y - f y) =ᵐ[μ] tensorH1ScalarLpNoncompact g u ∧
        (∀ y ∈ Ω, laplacian (Geometry.Connection.LeviCivita g) g h y = 2 * (n : ℝ)) ∧
        (∫ y, sharpPoissonEnergy g n δ h y
          ∂μ[|riemannianBallOf g x (2 * Real.sqrt s)]) ≤
            (poissonFullAverageConstant n * CV * CE) * η ∧
        (∀ y ∈ riemannianBallOf g x (2 * Real.sqrt s), normGradSqFun g h y ≤ CH * s) ∧
        (∫ y, squaredDistanceDefect g h y ^ 2
          ∂μ[|riemannianBallOf g x (2 * Real.sqrt s)]) ≤ CS * s ^ 2 * η ∧
        (∀ y ∈ riemannianBallOf g x (2 * Real.sqrt s), |h y - f y| ≤ ε * s) := by
  dsimp only
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let n := Module.finrank ℝ E
  let CE := 16 / (gaussianLowerCoefficient n C 12 * v)
  let CV := Real.exp ((n - 1 : ℕ) : ℝ) * 3 ^ n
  let CG := 16 * n * dirichletPoincareConstant n * CV * CE
  let CW := 256 * n * dirichletPoincareConstant n ^ 2 * CV * CE
  let CQ := 1024 * scalarDefectPoincareConstant n * (C + 72) * CE
  let F0 := 16 * (C + 8)
  let CH := 2 * constantPoissonGradientBound n * (F0 + CG)
  let CD := Real.exp ((n - 1 : ℕ) : ℝ) * 2 ^ n
  let CS := CD * (2 * CQ + 8 * (CH + F0) * CG + 64 * CW)
  have hCE : 0 < CE := div_pos (by norm_num) (mul_pos (gaussianLowerCoefficient_pos n C 12) hv)
  have hCV : 0 < CV := by dsimp only [CV]; positivity
  have hCG : 0 ≤ CG := by
    have hD := dirichletPoincareConstant_pos n
    dsimp only [CG]
    positivity
  have hCD : 0 ≤ CD := by dsimp only [CD]; positivity
  have hF0 : 0 ≤ F0 := by dsimp only [F0]; positivity
  obtain ⟨s, hs, u, h, hhs, hhu, hΔ, hgi, hwi, hG, hW, hQ, hE⟩ :=
    A.exists_heatPoisson_fullEnergy K hg hn hδ hC hRic ht hv x
      hscale hinner hlog hvol hanchor hbudget
  have hs0 : 0 < s := ht.trans_le hs.1
  have hη0 : 0 ≤ η := hη.1
  let f := normalizedHeatPotential g n K.density s x
  let Ω := riemannianBallOf g x (4 * Real.sqrt s)
  have hf := K.normalizedHeatPotential_smooth n hs0 x
  have hheat : ContMDiff I 𝓘(ℝ, ℝ) ∞ (heatPotential n K.density s x) := by
    unfold heatPotential
    exact contMDiff_const.mul (K.heatLogDensity_smooth n hs0 x)
  have hF : ∀ y ∈ Ω, normGradSqFun g f y ≤ F0 * s := by
    intro y hy
    have hy12 := riemannianBallOf_mono g x
      (show 4 * Real.sqrt s ≤ 12 * Real.sqrt s by nlinarith only [Real.sqrt_nonneg s]) hy
    have hb := K.normGradSq_heatPotential_le n hs0 hy (hlog s hs y hy12)
    have heq : normGradSqFun g f y = normGradSqFun g (heatPotential n K.density s x) y := by
      dsimp only [f, normalizedHeatPotential, normGradSqFun]
      rw [grad_normalizedPotential g hheat]
    rw [heq]
    simp only [show (4 : ℝ) ^ 2 / 2 = 8 by norm_num] at hb
    dsimp only [F0]
    nlinarith only [hb]
  have hscale₄ : δ * (4 * Real.sqrt s) ≤ 1 := by
    nlinarith only [hscale s hs, mul_nonneg hδ (Real.sqrt_nonneg s)]
  have hscale₁ : δ * Real.sqrt s ≤ 1 := by
    nlinarith only [hscale s hs, mul_nonneg hδ (Real.sqrt_nonneg s)]
  have hCW : 0 < CW := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by dsimp only [n]; omega : 0 < n)
    have hD := dirichletPoincareConstant_pos n
    dsimp only [CW]
    positivity
  have hsmall' : CW * η ≤ localL2SupThreshold n
      (Real.sqrt (2 * (2 * interiorPoissonGradientBound n * (F0 + CG) + F0))) ε := by
    change η ≤ localL2SupThreshold n
      (Real.sqrt (2 * (2 * interiorPoissonGradientBound n * (F0 + CG) + F0))) ε / CW
      at hsmall
    have hb := (le_div_iff₀ hCW).mp hsmall
    nlinarith only [hb]
  have hsup := poissonCorrection_abs_sub_le g hg hn x hδ
    (Real.sqrt_pos.mpr hs0) hscale₁ hRic hCG hη.2 hε hf hhs (2 * (n : ℝ)) hΔ
    (by simpa only [Real.sq_sqrt hs0.le] using hF) hgi hwi.integrableOn
    (by simpa only [Real.sq_sqrt hs0.le] using hG)
    (by simpa only [show Real.sqrt s ^ 4 = s ^ 2 by nlinarith [Real.sq_sqrt hs0.le]] using hW)
    hsmall'
  obtain ⟨_hhi, hpoint, _hqi, hdefect⟩ := poissonCorrection_scalarDefect_le g hg hn x hδ
    (by positivity : 0 < 4 * Real.sqrt s) hscale₄ hRic hf hhs (2 * (n : ℝ)) hΔ hF
    hgi hwi.integrableOn hG hW hQ
  have hr : (4 * Real.sqrt s) / 2 = 2 * Real.sqrt s := by ring
  rw [hr] at hpoint hdefect
  let Hraw := 2 * constantPoissonGradientBound n * (F0 * s + CG * s * η)
  have hH : Hraw ≤ CH * s := by
    have hm := mul_le_mul_of_nonneg_left hη.2 (show 0 ≤ CG * s by positivity)
    have hC0 := (constantPoissonGradientBound_pos n).le
    have hb := mul_le_mul_of_nonneg_left hm
      (show 0 ≤ 2 * constantPoissonGradientBound n by positivity)
    dsimp only [Hraw, CH]
    nlinarith only [hb]
  refine ⟨s, hs, u, h, hhs, hhu, hΔ, hE, ?_, ?_, ?_⟩
  · intro y hy
    exact (hpoint y hy).trans hH
  · change (∫ y, squaredDistanceDefect g h y ^ 2
        ∂μ[|riemannianBallOf g x (2 * Real.sqrt s)]) ≤ CS * s ^ 2 * η
    change (∫ y, squaredDistanceDefect g h y ^ 2
        ∂μ[|riemannianBallOf g x (2 * Real.sqrt s)]) ≤
      CD * (2 * (CQ * s ^ 2 * η) + 8 * (Hraw + F0 * s) * (CG * s * η) +
        64 * (CW * s ^ 2 * η)) at hdefect
    have hG0 : 0 ≤ CG * s * η := by positivity
    have hterm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hH (le_refl (F0 * s))) (by norm_num : (0 : ℝ) ≤ 8)) hG0
    have hb := hdefect.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl hterm) le_rfl) hCD)
    dsimp only [CS]
    convert hb using 1
    ring
  · intro y hy
    simpa only [Real.sq_sqrt hs0.le] using hsup y hy

end CheegerJiangNaber
