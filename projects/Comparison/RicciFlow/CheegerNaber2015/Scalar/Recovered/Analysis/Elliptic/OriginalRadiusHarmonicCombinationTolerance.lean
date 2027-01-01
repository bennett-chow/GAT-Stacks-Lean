/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.OriginalRadiusGradientTolerance
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Metric.GradientCombinationIntegral
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Operator.LocalHarmonicCombination

/-! One original Gram-error tolerance controls all unit harmonic combinations. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Finset
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
universe u

/-- A tolerance chosen before all geometric data and every coefficient vector
controls all unit scalar combinations on the original B_R from the original B_(2R)
Gram-entry square errors. No component or vector gradient bound is an input. -/
theorem exists_pos_original_radius_harmonic_combination_tolerance
    (hn : 2 ≤ Module.finrank ℝ E) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (_ : RiemannianMetricComplete g)
    (o : M) (R : ℝ) (_ : 0 < R),
    letI : MeasurableSpace M := borel M
    ∀ (_ : ricciBoundedBelowOn g (riemannianBallOf g o (2 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ) / R ^ 2))
    (v : Fin k → M → ℝ) (_ : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (v i) (riemannianBallOf g o (2 * R)))
    (_ : ∀ i x, x ∈ riemannianBallOf g o (2 * R) → laplacian (LeviCivita g) g (v i) x = 0)
    (_ : ∀ i j, IntegrableOn (fun x =>
      (g.inner x (gradFun g (v i) x) (gradFun g (v j) x) - if i = j then 1 else 0) ^ 2)
      (riemannianBallOf g o (2 * R)) (riemannianVolumeMeasure I M g))
    (_ : ∀ i j, (∫ x in riemannianBallOf g o (2 * R),
      (g.inner x (gradFun g (v i) x) (gradFun g (v j) x) - if i = j then 1 else 0) ^ 2
        ∂riemannianVolumeMeasure I M g) ≤
      δ ^ 2 * (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (2 * R))),
    ∀ c : Fin k → ℝ, (∑ i, c i ^ 2) = 1 → ∀ x ∈ riemannianBallOf g o R,
      normGradSqFun g (fun y => ∑ i, c i * v i y) x ≤ 1 + η ∧
        Real.sqrt (normGradSqFun g (fun y => ∑ i, c i * v i y) x) ≤ 1 + η := by
  obtain ⟨ε, hε, hε1, hgood⟩ :=
    exists_pos_original_radius_gradient_tolerance (I := I) hn hη
  let δ := ε / ((k : ℝ) + 1)
  have hden : 0 < (k : ℝ) + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  have hδeq : δ * ((k : ℝ) + 1) = ε := div_mul_cancel₀ _ hden.ne'
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hδε : δ ≤ ε := by nlinarith only [hδeq, mul_nonneg hδ.le hk]
  have hkd : (k : ℝ) * δ ≤ ε := by nlinarith only [hδeq, hδ.le]
  refine ⟨δ, hδ, hδε.trans hε1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg o R hR
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hRic v hv hharm hGi hG c hc
  have hU := isOpen_lt (continuous_riemannianEDist g o)
    (continuous_const (y := ENNReal.ofReal (2 * R)))
  have hRicε : ricciBoundedBelowOn g (riemannianBallOf g o (2 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-ε) / R ^ 2) := by
    intro x hx w
    have hh := hRic x hx w
    have hm : 0 ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hcoef := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (neg_le_neg hδε) hm) (sq_nonneg R)
    exact (mul_le_mul_of_nonneg_right hcoef (metric_inner_self_nonneg g x w)).trans hh
  obtain ⟨hf, hfharm⟩ := contMDiffOn_harmonic_combination g v hU hv hharm c
  obtain ⟨hfi, herror⟩ := integral_gradient_combination_error_sq_le
    g v hU hv (riemannianVolumeMeasure I M g) hGi hG c hc
  have he : (∫ x in riemannianBallOf g o (2 * R),
      (normGradSqFun g (fun y => ∑ i, c i * v i y) x - 1) ^ 2
        ∂riemannianVolumeMeasure I M g) ≤
      ε ^ 2 * (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (2 * R)) :=
    herror.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hk hδ.le) hkd 2) measureReal_nonneg)
  exact hgood M g hg o R hR hRicε _ hf hfharm hfi he
end DifferentialGeometry
