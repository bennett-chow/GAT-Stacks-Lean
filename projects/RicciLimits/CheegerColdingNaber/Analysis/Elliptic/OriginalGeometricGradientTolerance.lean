/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.OriginalGeometricSobolevGradient

/-! A uniform tolerance for original-error sharp gradients on inner half-balls. -/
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

/-- A sharp-gradient tolerance is chosen before every manifold, metric, center
and harmonic function, from dimension, inner radii and the requested target tolerance. The original
B2 squared error and Ricci bound are the only smallness assumptions. -/
theorem exists_pos_original_gradient_tolerance_of_local_ricci
    (hn : 2 ≤ Module.finrank ℝ E) {a b η : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1 / 2) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (_ : RiemannianMetricComplete g) (o : M),
    letI : MeasurableSpace M := borel M
    ∀ (_ : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ)))
    (u : M → ℝ) (_ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o 2))
    (_ : ∀ x ∈ riemannianBallOf g o 2, laplacian (LeviCivita g) g u x = 0)
    (_ : IntegrableOn (fun x => (normGradSqFun g u x - 1) ^ 2)
      (riemannianBallOf g o 2) (riemannianVolumeMeasure I M g))
    (_ : (∫ x in riemannianBallOf g o 2, (normGradSqFun g u x - 1) ^ 2
      ∂riemannianVolumeMeasure I M g) ≤
      δ ^ 2 * (riemannianVolumeMeasure I M g).real (riemannianBallOf g o 2)) ,
    ∀ x ∈ riemannianBallOf g o a,
      normGradSqFun g u x ≤ 1 + η ∧ Real.sqrt (normGradSqFun g u x) ≤ 1 + η := by
  let S := 2 * (localRicciSobolevBound (Module.finrank ℝ E) (1 / 60)) ^ 2
  let K := Real.sqrt (Real.exp (2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
    4 ^ Module.finrank ℝ E)
  have hK : 0 < K := by dsimp only [K]; positivity
  let C := ricciMoserMeanValueBound (Module.finrank ℝ E) a b
    (4 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) S
  have hC : 0 < C := Real.exp_pos _
  let δ := min 1 (min (1 / K) (η / (2 * C * K)))
  have hδ : 0 < δ := lt_min (by norm_num)
    (lt_min (by positivity) (div_pos hη (by positivity)))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hsmall : K * δ ≤ 1 := by
    have hh : δ ≤ 1 / K := (min_le_right _ _).trans (min_le_left _ _)
    exact (mul_le_mul_of_nonneg_left hh hK.le).trans_eq (by field_simp)
  have hcost : 2 * C * (K * δ) ≤ η := by
    have hh : δ ≤ η / (2 * C * K) := (min_le_right _ _).trans (min_le_right _ _)
    have hh' := (le_div_iff₀ (by positivity : 0 < 2 * C * K)).mp hh
    nlinarith only [hh']
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg o
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hRic u hu hharm hGi hG x hx
  have hh := normGradSq_le_one_add_original_error_of_local_ricci
    g hg hn o ha hab hb hδ hsmall hRic hu hharm hGi hG x hx
  have he : normGradSqFun g u x ≤ 1 + η := by
    change normGradSqFun g u x ≤ 1 + 2 * C * (K * δ) at hh
    linarith only [hh, hcost]
  refine ⟨he, ?_⟩
  apply (Real.sqrt_le_iff).mpr
  constructor
  · positivity
  · nlinarith only [he, sq_nonneg η, hη]
end DifferentialGeometry
