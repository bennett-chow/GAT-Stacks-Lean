/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartKernelNashLocal
import RicciFlow.Bamler.Structure.ChartKernelGaussianAsymptotics

/-! # Universe-polymorphic siblings of the chart Gaussian statements (add-only, Lane C)

Each `…StatementU.{u}` is the existing statement with the manifold `M : Type u` instead of
`M : Type`; nothing else changes. At `u = 0` each is the original statement (`…_of_U`, by `id`).
Consumers whose chart carrier lives in `Type u` (Lane B's adapter for `MetricFlow.{u}`) target
the `U` form. The proofs are chart-local and do not depend on the universe. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel (IsConjugateHeatOn borelOf borelSpace_borelOf)
open RicciFlow.Analysis.Heat.BlowUp (densityMeasure)
open scoped Topology ENNReal NNReal Manifold ContDiff

universe u

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-- `ChartKernelPointwiseGaussianStatement` with `M : Type u`. -/
def ChartKernelPointwiseGaussianStatementU : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] [T2Space M]
    [SigmaCompactSpace M] (g : ℝ → SmoothRiemannianMetric (𝓡 m) M) (J : Set ℝ),
    J.OrdConnected → RicciFlow.Geometry.IsRicciFlowOn g J → ∀ t : ℝ, J ∈ 𝓝 t →
    ∀ (p : M) (v : ℝ → M → ℝ),
    (∀ c ∈ J, ∀ d, c ≤ d → d < t → IsConjugateHeatOn g c d v) →
    (∀ s ∈ J, s < t → ∀ y, 0 ≤ v s y) →
    (∀ s ∈ J, s < t → densityMeasure g v s univ ≤ 1) →
    (∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ s ∈ J, t - τ₀ < s → s < t →
      1 - ENNReal.ofReal ε ≤
        densityMeasure g v s (riemannianBallOf (g s) p (D * Real.sqrt (t - s)))) →
    ∀ R ε : ℝ, 0 < ε → ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ < τ₁ →
      ∀ q ∈ riemannianBallOf (g (t - τ)) p (R * Real.sqrt τ), 0 < v (t - τ) q ∧
        |-Real.log (v (t - τ) q) - (m : ℝ) / 2 * Real.log (4 * Real.pi * τ) -
          (riemannianEDistOf (g (t - τ)) p q).toReal ^ 2 / (4 * τ)| ≤ ε

/-- At `u = 0` the sibling is the original. -/
theorem chartKernelPointwiseGaussianStatement_of_U
    (h : ChartKernelPointwiseGaussianStatementU.{0}) :
    ChartKernelPointwiseGaussianStatement := h

/-- `SmallBallGaussianVolumeStatement` with `M : Type u`. -/
def SmallBallGaussianVolumeStatementU : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] [T2Space M]
    [SigmaCompactSpace M] (g : ℝ → SmoothRiemannianMetric (𝓡 m) M) (J : Set ℝ),
    RicciFlow.Geometry.IsRicciFlowOn g J → ∀ t : ℝ, J ∈ 𝓝 t →
    ∀ (p : M) (F : ℝ → ℝ), Continuous F → ∀ R : ℝ,
    Tendsto (fun τ : ℝ => (τ ^ ((m : ℝ) / 2))⁻¹ *
        ∫ q in riemannianBallOf (g (t - τ)) p (R * Real.sqrt τ),
          F ((riemannianEDistOf (g (t - τ)) p q).toReal / Real.sqrt τ)
          ∂riemannianVolumeMeasure (𝓡 m) M (g (t - τ)))
      (𝓝[>] 0) (𝓝 (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R, F ‖y‖))

/-- At `u = 0` the sibling is the original. -/
theorem smallBallGaussianVolumeStatement_of_U
    (h : SmallBallGaussianVolumeStatementU.{0}) :
    SmallBallGaussianVolumeStatement := h

/-- `ChartKernelGaussianAsymptoticsStatement` with `M : Type u`. -/
def ChartKernelGaussianAsymptoticsStatementU : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] [T2Space M]
    [SigmaCompactSpace M] (g : ℝ → SmoothRiemannianMetric (𝓡 m) M) (J : Set ℝ),
    J.OrdConnected → RicciFlow.Geometry.IsRicciFlowOn g J → ∀ t : ℝ, J ∈ 𝓝 t →
    ∀ (p : M) (v : ℝ → M → ℝ),
    (∀ c ∈ J, ∀ d, c ≤ d → d < t → IsConjugateHeatOn g c d v) →
    (∀ s ∈ J, s < t → ∀ y, 0 ≤ v s y) →
    (∀ s ∈ J, s < t → densityMeasure g v s univ ≤ 1) →
    (∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ s ∈ J, t - τ₀ < s → s < t →
      1 - ENNReal.ofReal ε ≤
        densityMeasure g v s (riemannianBallOf (g s) p (D * Real.sqrt (t - s)))) →
    ∀ R ε : ℝ, 0 < ε → ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ < τ₁ →
      (∀ q ∈ riemannianBallOf (g (t - τ)) p (R * Real.sqrt τ), 0 < v (t - τ) q ∧
        |-Real.log (v (t - τ) q) - (m : ℝ) / 2 * Real.log (4 * Real.pi * τ) -
          (riemannianEDistOf (g (t - τ)) p q).toReal ^ 2 / (4 * τ)| ≤ ε) ∧
      ENNReal.ofReal (1 / 2) ≤ densityMeasure g v (t - τ)
        (riemannianBallOf (g (t - τ)) p (Real.sqrt (8 * m * τ))) ∧
      gaussTruncMoment m R - ε ≤ ∫ q in riemannianBallOf (g (t - τ)) p (R * Real.sqrt τ),
        (riemannianEDistOf (g (t - τ)) p q).toReal ^ 2 / (4 * τ) ∂densityMeasure g v (t - τ)

/-- At `u = 0` the sibling is the original. -/
theorem chartKernelGaussianAsymptoticsStatement_of_U
    (h : ChartKernelGaussianAsymptoticsStatementU.{0}) :
    ChartKernelGaussianAsymptoticsStatement := h

/-- `ChartKernelNashLocalStatement` with `M : Type u`. -/
def ChartKernelNashLocalStatementU : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] [T2Space M]
    [SigmaCompactSpace M] (g : ℝ → SmoothRiemannianMetric (𝓡 m) M) (J : Set ℝ),
    J.OrdConnected → RicciFlow.Geometry.IsRicciFlowOn g J → ∀ t : ℝ, J ∈ 𝓝 t →
    ∀ (p : M) (v : ℝ → M → ℝ),
    (∀ c ∈ J, ∀ d, c ≤ d → d < t → IsConjugateHeatOn g c d v) →
    (∀ s ∈ J, s < t → ∀ y, 0 ≤ v s y) →
    (∀ s ∈ J, s < t → densityMeasure g v s univ ≤ 1) →
    (∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ s ∈ J, t - τ₀ < s → s < t →
      1 - ENNReal.ofReal ε ≤
        densityMeasure g v s (riemannianBallOf (g s) p (D * Real.sqrt (t - s)))) →
    ∀ η : ℝ, 0 < η → ∃ R : ℝ, 0 < R ∧ ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ < τ₁ →
      densityMeasure g v (t - τ) (riemannianBallOf (g (t - τ)) p (R * Real.sqrt τ))ᶜ
          ≤ ENNReal.ofReal η ∧
      (m : ℝ) / 2 - η ≤ ∫ q in riemannianBallOf (g (t - τ)) p (R * Real.sqrt τ),
        (-Real.log (v (t - τ) q) - (m : ℝ) / 2 * Real.log (4 * Real.pi * τ))
          ∂densityMeasure g v (t - τ)

/-- At `u = 0` the sibling is the original. -/
theorem chartKernelNashLocalStatement_of_U
    (h : ChartKernelNashLocalStatementU.{0}) :
    ChartKernelNashLocalStatement := h

end RicciFlow.Bamler.Structure
