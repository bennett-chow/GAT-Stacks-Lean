/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.CovectorMassDerivative

/-! SOURCE only: complete statements and unelaborated proof candidates. -/

noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff ENNReal Manifold Topology
namespace Pro.MovingMass
open Pro.MovingHodge Yuan.MovingSourceTrace
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}
private local instance physicalMeasurable : MeasurableSpace M := borel M
private local instance physicalBorel : BorelSpace M := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
/-- Reverse-clock pointwise vector metric and physical density derivatives. -/
def ReversePointDerivative
    [BoundarylessManifold I M] : Prop :=
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn S →
  ∀ (h : SmoothRiemannianMetric I M) c τ, c - τ ∈ D.regular → ∀ x : M,
    (∀ v w : TangentSpace I x,
      HasDerivAt (fun q => (S.base.metric (c - q)).inner x v w)
        (2 * ricciTensor (S.base.metric (c - τ)) x v w) τ) ∧
    HasDerivAt (fun q => density h (S.base.metric (c - q)) x)
      (S.scalar (c - τ) x * density h (S.base.metric (c - τ)) x) τ
/-- The scalar-curvature sign is positive before subtracting twice the form. -/
theorem reversed_density_metric_product {ρ q : ℝ → ℝ} {t R Q : ℝ}
    (hρ : HasDerivAt ρ (R * ρ t) t) (hq : HasDerivAt q (2 * Q) t) :
    HasDerivAt (fun r => ρ r * q r) (ρ t * (2 * Q + R * q t)) t := by
  convert hρ.mul hq using 1
  ring
/-- Whole actual reversed-vector family, including spatial integration. -/
def ReversedDerivativeFamily
    [BoundarylessManifold I M] : Prop :=
  ReversePointDerivative (I := I) (M := M) (D := D) ∧
  VectorMassContract (I := I) (M := M) (D := D)

end Pro.MovingMass
