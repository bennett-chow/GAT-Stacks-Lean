/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.InverseStatement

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
/-- The actual derivative coefficient, defined by differentiation in the original fiber. -/
def covCoefficientDot (S : SolutionOn (I := I) (M := M) D)
    (h : SmoothRiemannianMetric I M) (t : ℝ) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) : TangentSpace I x →L[ℝ] ℝ :=
  deriv (fun r => covCoefficient h (S.base.metric r) x α) t
/-- Uniform first-order remainder is a produced local estimate sufficient for
operator-norm differentiation; pointwise differentiation alone is insufficient. -/
def UniformRemainderContract : Prop :=
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn S →
  ∀ (h : SmoothRiemannianMetric I M) (K : Set M), IsCompact K →
  ∀ t ∈ D.regular, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ q : ℝ, |q-t| < δ → ∀ x ∈ K, ∀ α : TangentSpace I x →L[ℝ] ℝ,
      covNorm h x (covCoefficient h (S.base.metric q) x α -
        covCoefficient h (S.base.metric t) x α - (q-t) • covCoefficientDot S h t x α) ≤
          ε * |q-t| * covNorm h x α
/-- Derivative of the actual bilinear physical mass after constructing A in operator norm. -/
theorem coefficient_derivative_pair
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {A : ℝ → W →L[ℝ] W} {dA : W →L[ℝ] W} {t : ℝ}
    (hA : HasDerivAt A dA t) (u v : W) :
    HasDerivAt (fun r => inner ℝ (A r u) v) (inner ℝ (dA u) v) t := by
  simpa using (hA.clm_apply (hasDerivAt_const t u)).inner ℝ (hasDerivAt_const t v)
/-- Literal approved physical conclusion, strengthened by actual core realization. -/
def MovingMultiplierContract [I.Boundaryless] : Prop :=
  CovectorMassMultiplierContract (I := I) (M := M) (D := D) ∧
  UniformRemainderContract (I := I) (M := M) (D := D)

end Pro.MovingMass
