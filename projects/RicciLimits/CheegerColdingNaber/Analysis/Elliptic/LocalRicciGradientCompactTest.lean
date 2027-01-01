/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.RicciBallCompactPowerTest
import CheegerColdingNaber.Analysis.Elliptic.LocalGradientKato

/-! Compact power tests of the actual regularized harmonic gradient. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor0SBundle Integral.Measure Integral.DivergenceTheorem Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The regularized length of a local harmonic gradient supplies actual compact
Sobolev tests, including at critical points, with energy uniform in regularization. -/
theorem exists_compact_regularized_gradient_test
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {a b p κ ε : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2) (hp : 2 ≤ p)
    (hκ : 0 ≤ κ) (hκn : κ ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) (hε : 0 < ε)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2) (-κ))
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o 2))
    (hharm : ∀ x ∈ riemannianBallOf g o 2, laplacian (LeviCivita g) g u x = 0) :
    let f := fun x => Real.sqrt (ε + normGradSqFun g u x)
    ∃ ψ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ riemannianClosedBallOf g o ((a + b) / 2) ∧ (∀ x, 0 ≤ ψ x) ∧
      EqOn ψ (fun x => f x ^ (p / 2)) (riemannianClosedBallOf g o a) ∧
      IntegrableOn (fun x => f x ^ p) (riemannianClosedBallOf g o ((a + b) / 2))
        (riemannianVolumeMeasure I M g) ∧
      Integrable (normGradSqFun g ψ) (riemannianVolumeMeasure I M g) ∧
      (∫ x, ψ x ^ 2 ∂riemannianVolumeMeasure I M g) ≤
        ∫ x in riemannianClosedBallOf g o ((a + b) / 2), f x ^ p
          ∂riemannianVolumeMeasure I M g ∧
      (∫ x, normGradSqFun g ψ x ∂riemannianVolumeMeasure I M g) ≤
        (Analysis.ricciCutoffGapBound (Module.finrank ℝ E) / (b - a) ^ 2 + p * κ / 2) *
          ∫ x in riemannianClosedBallOf g o ((a + b) / 2), f x ^ p
            ∂riemannianVolumeMeasure I M g := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hU := isOpen_lt (continuous_riemannianEDist g o) (continuous_const (y := ENNReal.ofReal 2))
  have hRic' : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)) := by
    intro x hx v
    exact (mul_le_mul_of_nonneg_right (neg_le_neg hκn)
      (metric_inner_self_nonneg g x v)).trans (hRic x hx v)
  exact exists_compact_power_test_of_local_ricci g hg hn o ha hab hb hp hκ hRic'
    (contMDiffOn_regularized_gradient_norm g hU hu hε)
    (fun x _ => Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hε (normGradSqFun_nonneg g u x)))
    (fun _ hx => laplacian_regularized_gradient_norm_ge_of_contMDiffOn_harmonic
      g hU hu hharm hκ hε hRic hx)
end DifferentialGeometry
