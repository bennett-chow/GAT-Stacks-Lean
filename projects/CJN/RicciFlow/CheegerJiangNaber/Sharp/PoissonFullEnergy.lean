/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.PoissonCorrection
import RicciFlow.CheegerJiangNaber.Sharp.DirichletTestUniform
import RicciFlow.CheegerJiangNaber.Sharp.PoissonErrorEnergy
import RicciFlow.CheegerJiangNaber.Sharp.PoissonEnergyTransfer

/-! Actual ball Poisson corrections with full interior Hessian-Ricci energy control. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff
namespace CheegerJiangNaber
open DifferentialGeometry Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure
  Analysis.Sobolev.IntrinsicLp Geometry.Operator Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers
open RicciFlow.Geometry.Operator

/-- Dimension-only coefficient for the full energy of the Poisson error. -/
def poissonErrorEnergyConstant (n : ℕ) : ℝ :=
  n * (2 + interiorBochnerConstant n * dirichletPoincareConstant n)

/-- Dimension-only coefficient for the shifted energy of the corrected potential. -/
def poissonFullEnergyConstant (n : ℕ) : ℝ := 2 + 2 * poissonErrorEnergyConstant n

/-- Positivity of the full error-energy coefficient. -/
theorem poissonErrorEnergyConstant_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < poissonErrorEnergyConstant n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hB := interiorBochnerConstant_pos hn
  have hD := dirichletPoincareConstant_pos n
  unfold poissonErrorEnergyConstant
  positivity

/-- Positivity of the corrected-potential coefficient. -/
theorem poissonFullEnergyConstant_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < poissonFullEnergyConstant n := by
  have hC := poissonErrorEnergyConstant_pos hn
  unfold poissonFullEnergyConstant
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Construct an actual zero-boundary Poisson correction with first-order error
estimates on the ball and full corrected error and output energies on the half
ball. Every coefficient is fixed by dimension before the metric and input. -/
theorem exists_ball_poisson_correction_fullEnergy [BoundarylessManifold I M]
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
      (∫ x in Ω, normGradSqFun g (fun z => h z - f z) x ∂μ) ≤
        (n * dirichletPoincareConstant n * R ^ 2) * ∫ x in Ω, sharpPoissonEnergy g n δ f x ∂μ ∧
      (∫ x in Ω, (h x - f x) ^ 2 ∂μ) ≤
        (n * dirichletPoincareConstant n ^ 2 * R ^ 4) *
          ∫ x in Ω, sharpPoissonEnergy g n δ f x ∂μ ∧
      (∫ x in A, sharpScalarEnergy g n δ (fun z => h z - f z) x ∂μ) ≤
        poissonErrorEnergyConstant n * ∫ x in Ω, sharpPoissonEnergy g n δ f x ∂μ ∧
      (∫ x in A, sharpPoissonEnergy g n δ h x ∂μ) ≤
        poissonFullEnergyConstant n * ∫ x in Ω, sharpPoissonEnergy g n δ f x ∂μ := by
  let μ := riemannianVolumeMeasure I M g
  let Ω := riemannianBallOf g o R
  let A := riemannianBallOf g o (R / 2)
  let n := Module.finrank ℝ E
  let CP := dirichletPoincareConstant n * R ^ 2
  let κ := ((n : ℝ) - 1) * δ ^ 2
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hΩ : IsOpen Ω := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hA : MeasurableSet A :=
    (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet
  have hsub : Ω ⊆ {x | riemannianEDistOf g o x ≤ ENNReal.ofReal R} := by
    intro x hx
    exact (show riemannianEDistOf g o x < ENNReal.ofReal R from hx).le
  have hΩc : IsCompact (closure Ω) := (hg.closedEBall_isCompact o R).of_isClosed_subset
    isClosed_closure (closure_minimal hsub
      (isClosed_le (continuous_riemannianEDist g o) continuous_const))
  have hCP : 0 ≤ CP := mul_nonneg (dirichletPoincareConstant_pos n).le (sq_nonneg R)
  obtain ⟨u, h, hhs, hhu, hheq, hgi, hhi, hge, hhe⟩ :=
    exists_sharpEnergy_poisson_correction g (by omega) δ hRic hΩ hΩc hCP
      (uniform_ball_dirichlet_test_bound g hg hn hδ hR hscale hRic o y hy) hf
  have hscale₁ : δ * R ≤ 1 := by nlinarith [mul_nonneg hδ hR.le]
  have hB0 : 0 ≤ interiorBochnerConstant n / R ^ 2 :=
    div_nonneg (interiorBochnerConstant_pos (show 1 ≤ n by dsimp only [n]; omega)).le (sq_nonneg R)
  have herr := integral_halfBall_poissonErrorEnergy_le g hg hn o hδ hR hscale₁ hRic
    hf hhs hheq hgi
  have herror : (∫ x in A, sharpScalarEnergy g n δ (fun z => h z - f z) x ∂μ) ≤
      poissonErrorEnergyConstant n * ∫ x in Ω, sharpPoissonEnergy g n δ f x ∂μ := by
    calc
      _ ≤ 2 * (n : ℝ) * (∫ x in Ω, sharpPoissonEnergy g n δ f x ∂μ) +
          interiorBochnerConstant n / R ^ 2 *
            (∫ x in Ω, normGradSqFun g (fun z => h z - f z) x ∂μ) := herr
      _ ≤ 2 * (n : ℝ) * (∫ x in Ω, sharpPoissonEnergy g n δ f x ∂μ) +
          interiorBochnerConstant n / R ^ 2 *
            ((CP * n) * ∫ x in Ω, sharpPoissonEnergy g n δ f x ∂μ) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hge hB0)
      _ = _ := by
        dsimp only [CP, poissonErrorEnergyConstant]
        field_simp
  let K := riemannianClosedBallOf g o (3 * R / 4)
  have hK : IsCompact K := hg.closedEBall_isCompact o (3 * R / 4)
  have hKU : K ⊆ Ω := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr (by linarith))
  have hAK : A ⊆ K := by
    intro x hx
    exact (show riemannianEDistOf g o x < ENNReal.ofReal (R / 2) from hx).le.trans
      (ENNReal.ofReal_le_ofReal (by linarith))
  have hfiE : IntegrableOn (sharpPoissonEnergy g n δ f) Ω μ :=
    (continuous_correctedHessianEnergy g 2 κ hf).continuousOn.integrableOn_compact hΩc
      |>.mono_set subset_closure
  have hhiE : IntegrableOn (sharpPoissonEnergy g n δ h) A μ :=
    integrableOn_correctedHessianEnergy g 2 κ hΩ hhs hK hKU hAK
  have hwiE : IntegrableOn (sharpScalarEnergy g n δ (fun z => h z - f z)) A μ := by
    change IntegrableOn (fun x => correctedJetEnergy g κ x
      (Geometry.Connection.hessTensorAt g (fun z => h z - f z) x)
      (gradFun g (fun z => h z - f z) x)) A μ
    simpa only [zero_smul, sub_zero] using
      integrableOn_correctedHessianEnergy (μ := μ) g 0 κ hΩ
        (hhs.sub hf.contMDiffOn) hK hKU hAK
  have hout := integral_sharpPoissonEnergy_le_input_add_error g (show 1 ≤ n by
    dsimp only [n]; omega) δ hRic hΩ hA (hAK.trans hKU) hf.contMDiffOn hhs hfiE hhiE hwiE
  refine ⟨u, h, hhs, hhu, hheq, hgi, hhi, ?_, ?_, herror, ?_⟩
  · convert hge using 1
    dsimp only [CP, n, μ, Ω]
    ring
  · convert hhe using 1
    dsimp only [CP, n, μ, Ω]
    ring
  · dsimp only [μ, Ω, A, n] at hout herror ⊢
    unfold poissonFullEnergyConstant
    nlinarith only [hout, herror]

end CheegerJiangNaber
