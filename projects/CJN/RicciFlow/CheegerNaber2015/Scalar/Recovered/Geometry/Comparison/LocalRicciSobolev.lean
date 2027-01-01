/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.LocalRicciNormalizedSobolev
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.LocalRicciSobolevConstant
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Integration.SobolevInterpolationHomogeneity
import RicciFlow.Geometry.Comparison.RiemannianBallVolume
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.RicciDyadicCoefficient
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.LocalFiniteAverageInitial
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Integration.SquareMassInterpolation
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Integration.SquareErrorDifference
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Integration.LpDyadicLimit
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.LocalFiniteAverageRate
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Measure.RiemannianFiniteMeanLimit
import Mathlib.Analysis.SpecificLimits.Basic
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Convex.FiniteMeanDifference
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Convex.FiniteBallAverageL2
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalRicciUniformOverlap

/-! Actual finite averaging operators with local Ricci L2 and pointwise bounds. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Metric Filter
open scoped Manifold ContDiff ENNReal ProbabilityTheory Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- One positive real constant depending only on dimension and averaging
radius controls the canonical Sobolev norm from original function and gradient
masses. The geometric assumptions are solely completeness and local Ricci. -/
theorem local_ricci_Sobolev_norm_le
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1 / 30)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    let n := Module.finrank ℝ E
    let q := 2 + 4 / (n : ℝ)
    let μ := riemannianVolumeMeasure I M g
    let V := μ (riemannianBallOf g o (1 / 2))
    eLpNorm f (ENNReal.ofReal q) (μ.restrict (riemannianClosedBallOf g o (1 / 2))) ≤
      ENNReal.ofReal (localRicciSobolevBound n r) *
        ((ENNReal.ofReal (∫ y in riemannianBallOf g o 1, f y ^ 2 ∂μ)) ^ (1 / (2 : ℝ)) +
          (ENNReal.ofReal (∫ y in riemannianBallOf g o 1,
            Geometry.Operator.normGradSqFun g f y ∂μ)) ^ (1 / (2 : ℝ))) *
        V ^ (1 / q - 1 / 2) := by
  have hh := local_ricci_normalized_Sobolev_bound g hg hn o hr hr1 hRic hf
  obtain ⟨h₀, h₁⟩ := local_ricci_Sobolev_coefficients_le_bound (Module.finrank ℝ E) r
  apply hh.trans
  apply mul_le_mul' _ le_rfl
  rw [mul_add]
  exact add_le_add (mul_le_mul' h₀ le_rfl) (mul_le_mul' h₁ le_rfl)

/-- Fixing the averaging radius gives a coefficient chosen only from dimension,
valid for every admissible manifold, metric, center and smooth scalar function. -/
theorem local_ricci_Sobolev_dimension_bound
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    let n := Module.finrank ℝ E
    let q := 2 + 4 / (n : ℝ)
    let μ := riemannianVolumeMeasure I M g
    let V := μ (riemannianBallOf g o (1 / 2))
    eLpNorm f (ENNReal.ofReal q) (μ.restrict (riemannianClosedBallOf g o (1 / 2))) ≤
      ENNReal.ofReal (localRicciSobolevBound n (1 / 60)) *
        ((ENNReal.ofReal (∫ y in riemannianBallOf g o 1, f y ^ 2 ∂μ)) ^ (1 / (2 : ℝ)) +
          (ENNReal.ofReal (∫ y in riemannianBallOf g o 1,
            Geometry.Operator.normGradSqFun g f y ∂μ)) ^ (1 / (2 : ℝ))) *
        V ^ (1 / q - 1 / 2) :=
  local_ricci_Sobolev_norm_le g hg hn o (by norm_num) (by norm_num) hRic hf
end DifferentialGeometry
