/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.OriginalNormalizedSobolevGradient

/-! Original-ball squared error gives sharp gradient excess, with explicit Sobolev input. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor0SBundle Integral.Measure Integral.DivergenceTheorem Geometry.Riemannian.VolumeComparison
  Analysis Analysis.Parabolic.Moser
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
universe u

/-- For a fixed normalized Sobolev constant, one tolerance is chosen before
any manifold, metric, center or harmonic function. The geometric Sobolev
hypothesis is still explicit and is not asserted by this theorem. -/
theorem exists_pos_original_gradient_tolerance_of_normalized_sobolev
    (hn : 2 ≤ Module.finrank ℝ E) {a b S η : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b < 2) (hS : 0 ≤ S) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (_ : RiemannianMetricComplete g) (o : M),
    letI : MeasurableSpace M := borel M
    ∀ (_ : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ)))
    (_ : ∀ ψ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ riemannianBallOf g o 2 →
      (∫ x, |ψ x| ^ (2 * parabolicMoserGain (Module.finrank ℝ E))
        ∂riemannianVolumeMeasure I M g) ^ (1 / parabolicMoserGain (Module.finrank ℝ E)) ≤
        (S * ((riemannianVolumeMeasure I M g).real (riemannianBallOf g o 2)) ^
          (1 / parabolicMoserGain (Module.finrank ℝ E) - 1)) *
          ((∫ x, normGradSqFun g ψ x ∂riemannianVolumeMeasure I M g) +
          ∫ x, ψ x ^ 2 ∂riemannianVolumeMeasure I M g))
    (u : M → ℝ) (_ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o 2))
    (_ : ∀ x ∈ riemannianBallOf g o 2, laplacian (LeviCivita g) g u x = 0)
    (_ : IntegrableOn (fun x => (normGradSqFun g u x - 1) ^ 2)
      (riemannianBallOf g o 2) (riemannianVolumeMeasure I M g))
    (_ : (∫ x in riemannianBallOf g o 2, (normGradSqFun g u x - 1) ^ 2
      ∂riemannianVolumeMeasure I M g) ≤
      δ ^ 2 * (riemannianVolumeMeasure I M g).real (riemannianBallOf g o 2)) ,
    ∀ x ∈ riemannianBallOf g o a,
      normGradSqFun g u x ≤ 1 + η ∧ Real.sqrt (normGradSqFun g u x) ≤ 1 + η := by
  let C := ricciMoserMeanValueBound (Module.finrank ℝ E) a b
    (4 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) S
  have hC : 0 < C := Real.exp_pos _
  let δ := min 1 (η / (2 * C))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hη (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hcost : 2 * C * δ ≤ η := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp (min_le_right 1 (η / (2 * C)))
    nlinarith only [hh]
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg o
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hRic hSob u hu hharm hGi hG x hx
  have hh := normGradSq_le_one_add_original_error_of_normalized_sobolev
    g hg hn o ha hab hb hδ hδ1 hS hRic hSob hu hharm hGi hG x hx
  have he : normGradSqFun g u x ≤ 1 + η := by
    change normGradSqFun g u x ≤ 1 + 2 * C * δ at hh
    linarith only [hh, hcost]
  refine ⟨he, ?_⟩
  apply (Real.sqrt_le_iff).mpr
  constructor
  · positivity
  · nlinarith only [he, sq_nonneg η, hη]
end DifferentialGeometry
