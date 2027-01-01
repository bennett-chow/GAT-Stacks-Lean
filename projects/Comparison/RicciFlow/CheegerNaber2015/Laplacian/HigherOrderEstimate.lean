/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.HarmonicMapSingularScale
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability
import DifferentialGeometry.Topology.SigmaCompactOpen

/-!
# The two higher-order estimates on a splitting ball

The scalar integrand in (1.27) is an extended nonnegative quotient. A positive
Hessian energy at a zero gradient has infinite pointwise weight. For (1.28)
the positive and negative Jordan measures may have infinite mass near the
boundary of the domain. Their sum gives their total variation on interior
balls because their supports are mutually singular in the measure sense.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Operator Geometry.Connection Geometry.Riemannian Tensor0SBundle
  Integral.Measure Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The weighted squared Hessian as an extended nonnegative function. -/
def weightedHessianEnergy (g : SmoothRiemannianMetric I M) (u : M → ℝ) (α : ℝ) (x : M) : ℝ≥0∞ :=
  ENNReal.ofReal (normSq0S g x 2 (hessTensorAt g u x)) /
    ENNReal.ofReal (Real.sqrt (normGradSqFun g u x) ^ (1 + α))

/-- Theorem 1.26's scalar and prefix estimates, on their respective original
balls. The variation and weighted integral are both compared as nonnegative
extended masses to the actual volume of the inner ball. -/
def HasHigherOrderSplittingEstimates (g : SmoothRiemannianMetric I M) {k : ℕ}
    (u : Fin k → M → ℝ) (o : M) (α ε : ℝ) : Prop :=
  let U : TopologicalSpace.Opens M := ⟨riemannianBallOf g o 2,
    isOpen_lt (continuous_riemannianEDist g o) continuous_const⟩
  let A := riemannianBallOf g o (3 / 2)
  let μ := riemannianVolumeMeasure I M g
  (∀ a : Fin k, (∫⁻ x in A, weightedHessianEnergy g (u a) α x ∂μ) < ENNReal.ofReal ε * μ A) ∧
  ∀ ℓ : Fin (k + 1),
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    letI : MeasurableSpace U := borel U
    let q := prefixDifferentialWedgeNorm g u ℓ
    let vol := riemannianVolumeMeasure I U (g.restrictOpen U)
    ∃ P N : Measure U, P.Regular ∧ N.Regular ∧
      IsFiniteMeasureOnCompacts P ∧ IsFiniteMeasureOnCompacts N ∧ P ⟂ₘ N ∧ N ≪ vol ∧
      N.singularPart vol = 0 ∧ P.singularPart vol (frontier {x : U | q x = 0})ᶜ = 0 ∧
      (P + N) ((Subtype.val : U → M) ⁻¹' A) < ENNReal.ofReal ε * μ A ∧
      (ℓ.val = 1 → P.singularPart vol = 0) ∧
      ∀ φ : C^∞⟮I, U; ℝ⟯, HasCompactSupport (φ : U → ℝ) →
        (∫ x : U, q x * ΔG (g.restrictOpen U) φ x ∂vol) = (∫ x, φ x ∂P) - ∫ x, φ x ∂N

end DifferentialGeometry
