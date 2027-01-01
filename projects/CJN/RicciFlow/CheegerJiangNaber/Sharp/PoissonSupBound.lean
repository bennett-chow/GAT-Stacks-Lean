/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.PoissonInteriorGradient
import RicciFlow.Analysis.Estimates.LocalL2Sup

/-! Uniform smallness of the actual Poisson correction from its existing L2 error.
This does not identify the normalized heat potential with squared distance. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ProbabilityTheory
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Integral.Measure
open RicciFlow.Analysis.Elliptic RicciFlow.Analysis.Estimates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same constant-Laplacian correction is uniformly small when its actual
L2 error is sufficiently small. The buffer is obtained from its original PDE,
input gradient bound and averaged gradient error. -/
theorem poissonCorrection_abs_sub_le (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    {δ R F G W η ε : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R) (hscale : δ * R ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (hG0 : 0 ≤ G) (hη : η ≤ 1) (hε : 0 < ε)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h (riemannianBallOf g o (4 * R)))
    (c : ℝ) (hΔ : ∀ x ∈ riemannianBallOf g o (4 * R),
      laplacian (LeviCivita g) g h x = c)
    (hF : ∀ x ∈ riemannianBallOf g o (4 * R), normGradSqFun g f x ≤ F * R ^ 2)
    (hgi : IntegrableOn (normGradSqFun g (fun x => h x - f x))
      (riemannianBallOf g o (4 * R)) (riemannianVolumeMeasure I M g))
    (hwi : IntegrableOn (fun x => (h x - f x) ^ 2)
      (riemannianBallOf g o (4 * R)) (riemannianVolumeMeasure I M g))
    (hG : (∫ x, normGradSqFun g (fun y => h y - f y) x
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (4 * R)]) ≤ G * R ^ 2 * η)
    (hW : (∫ x, (h x - f x) ^ 2
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (4 * R)]) ≤ W * R ^ 4 * η)
    (hsmall : W * η ≤ localL2SupThreshold (Module.finrank ℝ E)
      (Real.sqrt (2 * (2 * interiorPoissonGradientBound (Module.finrank ℝ E) * (F + G) + F))) ε) :
    ∀ x ∈ riemannianBallOf g o (2 * R), |h x - f x| ≤ ε * R ^ 2 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨_hhi, _hH, hdiff⟩ := poissonCorrection_threeQuarter_gradient_le
    g hg hn o hδ hR hscale hRic hG0 hη hf hh c hΔ hF hgi hG
  apply abs_le_of_average_sq_le_of_gradient_bound g hg o hδ hR hscale hRic
    (Real.sqrt_nonneg _) hε
    (((hh.sub hf.contMDiffOn).mono
      (riemannianBallOf_mono g o (by linarith : 3 * R ≤ 4 * R))).of_le (by simp)) hdiff hwi
  have hb := mul_le_mul_of_nonneg_right hsmall (pow_nonneg hR.le 4)
  exact hW.trans (by nlinarith only [hb])


end CheegerJiangNaber
