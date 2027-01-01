/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.Definitions
import RicciFlow.CheegerJiangNaber.Inputs

/-!
# Open complete-manifold heat-kernel estimates

Theorem 4.14 is expressed with the proposed necessary range `0 < ε < 4`:
the printed upper bounds have denominator `(4 - ε)t`. No existence or Gaussian
estimate is asserted by defining this proposition. The metric is fixed in time,
complete and connected, and every volume hypothesis uses Riemannian volume.
-/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure
  Geometry.Riemannian.BonnetMyers

universe u
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- The geometric and analytic content of the heat-kernel estimates at fixed
positive dimension, with a constant uniform over scale and manifold. -/
def GaussianHeatKernelEstimates (n : ℕ) (v ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (p : M), RiemannianMetricComplete g →
    RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * δ ^ 2) →
    (∀ r : ℝ, 0 < r → r ≤ δ⁻¹ →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v * r ^ n ≤ (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p r)) →
    ∃ K : PositiveHeatKernel g, ∀ t : ℝ, 0 < t → t ≤ 10 * (δ⁻¹) ^ 2 →
      ∀ x ∈ riemannianBallOf g p (10 * δ⁻¹), ∀ y ∈ riemannianBallOf g p (10 * δ⁻¹),
      let f := heatLogDensity n K.density t x
      let d := (riemannianEDistOf g x y).toReal
      (-C + d ^ 2 / ((4 + ε) * t) ≤ f y ∧ f y ≤ C + d ^ 2 / ((4 - ε) * t)) ∧
      t * g.inner y (gradFun g f y) (gradFun g f y) ≤ C + d ^ 2 / ((4 - ε) * t) ∧
      -C - d ^ 2 / ((4 + ε) * t) ≤ t * laplacian (LeviCivita g) g f y ∧
      t * laplacian (LeviCivita g) g f y ≤ C + d ^ 2 / ((4 - ε) * t)

/-- Explicit small-epsilon correction of the printed theorem's range. -/
def SmallEpsilonHeatKernelEstimates (n : ℕ) : Prop :=
  0 < n → ∀ v : ℝ, 0 < v → ∀ ε : ℝ, 0 < ε → ε < 4 →
    GaussianHeatKernelEstimates.{u} n v ε

end CheegerJiangNaber
