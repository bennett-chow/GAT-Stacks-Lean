/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.PhysicalCoefficientField
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportVariation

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
/-- Fixed covectors have positive inverse-metric Ricci variation. -/
def CovectorPointDerivative
    [BoundarylessManifold I M] : Prop :=
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn S →
  ∀ t ∈ D.regular, ∀ x : M, ∀ α β : TangentSpace I x →L[ℝ] ℝ,
    HasDerivAt (fun r => covPair (S.base.metric r) x α β)
      (2 * ricciTensor (S.base.metric t) x
        (metricSharp (S.base.metric t) x α.toLinearMap)
        (metricSharp (S.base.metric t) x β.toLinearMap)) t
/-- Density relative to any fixed reference, with no evolving reference hidden in the derivative. -/
def DensityDerivative : Prop :=
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn S →
  ∀ (h : SmoothRiemannianMetric I M) t, t ∈ D.regular → ∀ x,
    HasDerivAt (fun r => density h (S.base.metric r) x)
      (-S.scalar t x * density h (S.base.metric t) x) t
/-- Scalar product-rule calculation after the two geometric derivatives are obtained. -/
theorem density_cometric_product {ρ q : ℝ → ℝ} {t R Q : ℝ}
    (hρ : HasDerivAt ρ (-R * ρ t) t) (hq : HasDerivAt q (2 * Q) t) :
    HasDerivAt (fun r => ρ r * q r) (ρ t * (2 * Q - R * q t)) t := by
  convert hρ.mul hq using 1
  ring
/-- Full physical mass derivative remains a required output, not this helper's premise. -/
def DerivativeFamily
    [BoundarylessManifold I M] : Prop :=
  CovectorPointDerivative (I := I) (M := M) (D := D) ∧
  DensityDerivative (I := I) (M := M) (D := D) ∧
  CovectorMassContract (I := I) (M := M) (D := D)

end Pro.MovingMass
