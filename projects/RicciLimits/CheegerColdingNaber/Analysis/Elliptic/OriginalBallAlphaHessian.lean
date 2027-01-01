/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.OriginalBallPowerHessian
import CheegerColdingNaber.Analysis.Elliptic.PowerWeightedEnergy
import CheegerColdingNaber.Analysis.Integration.SquareMeanAbsolute
import CheegerColdingNaber.Geometry.Comparison.HigherOrderBallVolume
import CheegerColdingNaber.Geometry.Metric.GradientGramDerivative

/-! Original-ball positive-power weighted Hessian estimates with supplied cutoffs. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor0SBundle Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
universe u

/-- The exponent is chosen using only the dimension, before the tolerance,
cutoff bound, manifold and original harmonic function. Division at critical
points is the canonical zero extension; integrability is an output. -/
theorem exists_pos_original_ball_dimensional_alpha_hessian_lt :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ {D θ : ℝ}, 0 ≤ D → 0 < θ →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (_ : RiemannianMetricComplete g) (o : M)
    (u : M → ℝ)
    (_ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o 2))
    (_ : ∀ x ∈ riemannianBallOf g o 2, laplacian (LeviCivita g) g u x = 0)
    (_ : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ)))
    (η : C^∞⟮I, M; ℝ⟯) (_ : HasCompactSupport (η : M → ℝ))
    (_ : tsupport (η : M → ℝ) ⊆ riemannianBallOf g o 2)
    (_ : ∀ x, 0 ≤ η x) (_ : ∀ x, η x ≤ 1)
    (_ : ∀ x ∈ tsupport (η : M → ℝ), |ΔG g η x| ≤ D)
    (_ : EqOn (η : M → ℝ) (fun _ => 1) (riemannianBallOf g o (3 / 2))),
    letI : MeasurableSpace M := borel M
    ∀ (_ : IntegrableOn (fun x => (normGradSqFun g u x - 1) ^ 2)
      (riemannianBallOf g o 2) (riemannianVolumeMeasure I M g))
    (_ : (∫ x in riemannianBallOf g o 2, (normGradSqFun g u x - 1) ^ 2
      ∂riemannianVolumeMeasure I M g) ≤
      δ ^ 2 * (riemannianVolumeMeasure I M g).real (riemannianBallOf g o 2)),
    let H := fun x => normSq0S g x 2 (hessTensorAt g u x) /
      Real.sqrt (normGradSqFun g u x) ^ (1 + α)
    IntegrableOn H (riemannianBallOf g o (3 / 2)) (riemannianVolumeMeasure I M g) ∧
      (∫ x in riemannianBallOf g o (3 / 2), H x ∂riemannianVolumeMeasure I M g) /
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (3 / 2)) < θ := by
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn1 : 1 ≤ n := by
    change (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ)
    exact_mod_cast (show 1 ≤ Module.finrank ℝ E by
      have hp := NeZero.pos (Module.finrank ℝ E)
      omega)
  have hn : 0 < n := lt_of_lt_of_le zero_lt_one hn1
  let α := 1 / (2 * n)
  have hα : 0 < α := by dsimp [α]; positivity
  have heq : α * (2 * n) = 1 := div_mul_cancel₀ _ (by positivity)
  have hα1 : α < 1 := by nlinarith [mul_nonneg hα.le (sub_nonneg.mpr hn1)]
  have hcoef : 0 < 1 - (1 - (1 - α)) * ((Module.finrank ℝ E : ℝ) - 1) := by
    change 0 < 1 - (1 - (1 - α)) * (n - 1)
    nlinarith
  refine ⟨α, hα, hα1, ?_⟩
  intro D θ hD hθ
  have hh := exists_pos_original_ball_power_weighted_hessian_lt
    (I := I) (β := 1 - α) (by linarith) (by linarith) hcoef hD hθ
  have hp : (1 - α) - 2 = -(1 + α) := by ring
  simpa only [hp, Real.rpow_neg (Real.sqrt_nonneg _), div_eq_mul_inv] using! hh
end DifferentialGeometry
