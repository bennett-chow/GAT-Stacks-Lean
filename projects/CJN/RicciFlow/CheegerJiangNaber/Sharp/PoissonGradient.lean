/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.ConstantPoissonGradient
import RicciFlow.Analysis.Integration.PotentialDifference

/-! Pointwise gradient control of an actual Poisson correction from its input and error. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ProbabilityTheory
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Integral.Measure
open RicciFlow.Analysis.Elliptic RicciFlow.Analysis.Integration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The corrected function's actual gradient is integrable, and its interior
pointwise bound follows from the input gradient and normalized error energy. -/
theorem poissonCorrection_gradient_le (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    {δ R F G : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R) (hscale : δ * R ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h (riemannianBallOf g o R))
    (c : ℝ) (hΔ : ∀ x ∈ riemannianBallOf g o R, laplacian (LeviCivita g) g h x = c)
    (hF : ∀ x ∈ riemannianBallOf g o R, normGradSqFun g f x ≤ F)
    (hgi : IntegrableOn (normGradSqFun g (fun x => h x - f x)) (riemannianBallOf g o R)
      (riemannianVolumeMeasure I M g))
    (hG : (∫ x, normGradSqFun g (fun y => h y - f y) x
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R]) ≤ G) :
    IntegrableOn (normGradSqFun g h) (riemannianBallOf g o R) (riemannianVolumeMeasure I M g) ∧
      ∀ x ∈ riemannianBallOf g o (R / 2), normGradSqFun g h x ≤
        2 * constantPoissonGradientBound (Module.finrank ℝ E) * (F + G) := by
  let μ := riemannianVolumeMeasure I M g
  let Ω := riemannianBallOf g o R
  have hΩ : IsOpen Ω := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let : IsProbabilityMeasure μ[|Ω] := isProbabilityMeasure_cond_riemannianBall g hg o hR
  have hfi : IntegrableOn (normGradSqFun g f) Ω μ :=
    (normGradSqFun_contMDiff g hf).continuous.continuousOn
      |>.integrableOn_compact (hg.closedEBall_isCompact o R)
      |>.mono_set (by
        intro x hx
        exact (show riemannianEDistOf g o x < ENNReal.ofReal R from hx).le)
  have hm := riemannianBall_volume_ne_zero_ne_top g hg o hR
  have hficond : Integrable (normGradSqFun g f) μ[|Ω] := by
    unfold ProbabilityTheory.cond
    exact hfi.smul_measure (by simpa using hm.1)
  have hFavg : (∫ x, normGradSqFun g f x ∂μ[|Ω]) ≤ F := by
    have hb := integral_mono_ae hficond (integrable_const F)
      (ProbabilityTheory.ae_cond_of_forall_mem hΩ.measurableSet hF)
    simpa using hb
  obtain ⟨hhi, havg⟩ := average_normGradSq_le_input_add_difference g hΩ hf.contMDiffOn hh hfi hgi
  refine ⟨hhi, ?_⟩
  intro x hx
  have hb := normGradSq_halfBall_le_average_of_constant_laplacian g hg hn o hδ hR hscale
    hRic hh c hΔ hhi hx
  have havg' : (∫ x, normGradSqFun g h x ∂μ[|Ω]) ≤ 2 * (F + G) := by
    dsimp only [μ, Ω] at hFavg ⊢
    linarith only [havg, hFavg, hG]
  have hfinal := hb.trans (mul_le_mul_of_nonneg_left havg'
    (constantPoissonGradientBound_pos _).le)
  convert hfinal using 1
  ring

end CheegerJiangNaber
