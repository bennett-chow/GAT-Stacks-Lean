/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedReferenceSlice
import RicciFlow.Geometry.Curvature.Metric.NormConversion

/-! # Original ambient tests on a buffered interval about the marked level -/
noncomputable section
open Set Filter Metric MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal Manifold
universe u v
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {V : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {R : PhysicalTangentSequence S V} (B : PhysicalSourceSlabs R)

/-- Raw distance on the original, doubly rescaled compact manifold at physical
stage `B.index j` and time `t`. -/
def originalDist (j : ℕ) (t : ℝ) (x y : S.Space) : ℝ :=
  (riemannianEDistOf (R.physicalMetricFamily (B.index j) t) x y).toReal

/-- Finite geometric estimates in the original manifold. The majority set is an
arbitrary family `U` supplied separately by the source. No limiting measure,
curvature radius or regularity on a tangent slice enters these fields. -/
structure OriginalTubeTests {P : Type v} [MetricSpace P] (o : P) (u₀ η : ℝ)
    (z : ℕ → P → S.Space) (U : ℕ → Set S.Space) : Prop where
  distance : ∀ t : ℕ → ℝ, Tendsto t atTop (𝓝 u₀) → ∀ R ε : ℝ, 0 < ε →
    ∀ᶠ k in atTop, ∀ᶠ j in atTop, ∀ x ∈ closedBall o R, ∀ y ∈ closedBall o R,
      |B.originalDist j (t k) (z j x) (z j y) - dist x y| ≤ ε
  bounded : ∀ R : ℝ, ∃ A : ℝ, ∀ᶠ j in atTop, ∀ t : ℝ, |t-u₀| ≤ η →
    ∀ x ∈ closedBall o R, B.originalDist j t (z j o) (z j x) ≤ A
  cover : ∀ q : ℝ, 0 < q → ∃ I : Finset P, ∀ᶠ j in atTop, ∀ t : ℝ, |t-u₀| ≤ η →
    U j ⊆ ⋃ p ∈ I, riemannianBallOf (M := S.Space) (R.physicalMetricFamily (B.index j) t) (z j p) q
  curvature : ∃ C₀ C₁ : ℝ, ∀ A : ℝ, ∀ᶠ j in atTop, ∀ t : ℝ, |t-u₀| ≤ η →
    ∀ y : S.Space, B.originalDist j t (z j o) y ≤ A →
    ∀ w : ℝ, |w-u₀| ≤ η → curvDerivNorm 0 (R.physicalMetricFamily (B.index j) w) y ≤ C₀ ∧
      curvDerivNorm 1 (R.physicalMetricFamily (B.index j) w) y ≤ C₁

end BryantBlueprint.PhysicalSourceSlabs
