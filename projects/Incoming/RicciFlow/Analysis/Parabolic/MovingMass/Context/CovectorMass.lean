/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Context.Native
import RicciFlow.Analysis.Parabolic.MovingMass.Context.MassDerivative
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportVariation
/-! Actual covector mass/form definitions and source-level construction obligations. -/

noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open scoped ContDiff ENNReal Manifold Topology
namespace Pro.MovingHodge
open Yuan.MovingSourceTrace
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}
private local instance physicalMeasurable : MeasurableSpace M := borel M
private local instance physicalBorel : BorelSpace M := ⟨rfl⟩

/-- Compact support is the original topological support, including all components. -/
def covectorSupport (u : CovectorField I M) : Set M := closure {x | u x ≠ 0}
/-- Physical Ricci pairing on actual cotangent fibers. -/
def covectorRicci
    [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (u v : CovectorField I M) (x : M) : ℝ :=
  ricciTensor g x (metricSharp g x (u x).toLinearMap)
    (metricSharp g x (v x).toLinearMap)
/-- Actual covariant-gradient pairing, with the pointwise metric orthonormal frame. -/
def covectorGradient (g : SmoothRiemannianMetric I M)
    (u v : CovectorField I M) (x : M) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    covPair g x
      ((cotangentCov (LeviCivita g)).toFun u x (smoothOrthoFrame g x i x))
      ((cotangentCov (LeviCivita g)).toFun v x (smoothOrthoFrame g x i x))
/-- Spatial integration is restricted to the same actual domain. -/
def covectorMass (S : SolutionOn (I := I) (M := M) D) (Ω : Set M)
    (r : ℝ) (u v : CovectorField I M) : ℝ :=
  ∫ x in Ω, covPair (S.base.metric r) x (u x) (v x) ∂μ S r
/-- Positive-form sign for the forward Hodge equation. -/
def covectorForm
    [BoundarylessManifold I M]
    (S : SolutionOn (I := I) (M := M) D) (Ω : Set M)
    (r : ℝ) (u v : CovectorField I M) : ℝ :=
  ∫ x in Ω, covectorGradient (S.base.metric r) u v x +
    covectorRicci (S.base.metric r) u v x ∂μ S r
/-- Coefficient derivative of covector mass: inverse metric and volume both vary. -/
def covectorMassDot
    [BoundarylessManifold I M]
    (S : SolutionOn (I := I) (M := M) D) (Ω : Set M)
    (r : ℝ) (u v : CovectorField I M) : ℝ :=
  ∫ x in Ω, 2 * covectorRicci (S.base.metric r) u v x -
    S.scalar r x * covPair (S.base.metric r) x (u x) (v x) ∂μ S r
/-- Full geometric derivative to be constructed; no derivative equality is an input. -/
def CovectorMassContract
    [BoundarylessManifold I M] : Prop :=
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn S →
  ∀ (Ω : Set M), IsOpen Ω → IsCompact (closure Ω) →
  ∀ u v : CovectorField I M, CompactSmoothCovector u → CompactSmoothCovector v →
    covectorSupport u ⊆ Ω → covectorSupport v ⊆ Ω →
  ∀ r ∈ D.regular,
    HasDerivAt (fun t => covectorMass S Ω t u v) (covectorMassDot S Ω r u v) r
/-- Physical Ricci cancellation is under the same actual spatial integral. -/
theorem covector_energy_cancellation
    [BoundarylessManifold I M]
    (S : SolutionOn (I := I) (M := M) D) (Ω : Set M) (r : ℝ)
    (u : CovectorField I M)
    (hG : IntegrableOn (covectorGradient (S.base.metric r) u u) Ω (μ S r))
    (hQ : IntegrableOn (covectorRicci (S.base.metric r) u u) Ω (μ S r))
    (hR : IntegrableOn (fun x => S.scalar r x *
      covPair (S.base.metric r) x (u x) (u x)) Ω (μ S r)) :
    covectorMassDot S Ω r u u - 2 * covectorForm S Ω r u u =
      -2 * (∫ x in Ω, covectorGradient (S.base.metric r) u u x ∂μ S r) -
      ∫ x in Ω, S.scalar r x * covPair (S.base.metric r) x (u x) (u x) ∂μ S r := by
  unfold covectorMassDot covectorForm
  rw [integral_sub (hQ.const_mul 2) hR, integral_const_mul, integral_add hG hQ]
  ring
end Pro.MovingHodge
