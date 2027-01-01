/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.ReversedVectorMassDerivative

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
/-- Physical fixed-reference covector norm of a coefficient, without chart-norm substitution. -/
def CovBound (h : SmoothRiemannianMetric I M) (B : (x : M) →
    (TangentSpace I x →L[ℝ] ℝ) → (TangentSpace I x →L[ℝ] ℝ))
    (K : Set M) (C : ℝ) : Prop :=
  ∀ x ∈ K, ∀ α, covNorm h x (B x α) ≤ C * covNorm h x α
/-- The first spatial derivative estimate is stated directly on actual sections. -/
def CovFirstOrderBound (h g : SmoothRiemannianMetric I M) (K : Set M) (C : ℝ) : Prop :=
  ∀ u : CovectorField I M, CompactSmoothCovector u → ∀ x ∈ K,
    covectorGradient h (covAction h g u) (covAction h g u) x ≤
      C ^ 2 * (covPair h x (u x) (u x) + covectorGradient h u u x)
/-- All local constants are produced. There is no ambient compactness, nonzero dimension,
or prescribed near-conclusion coefficient estimate. -/
def CompactCoefficientContract : Prop :=
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn S →
  ∀ a b : ℝ, a ≤ b → Icc a b ⊆ D.regular →
  ∀ K : Set M, IsCompact K → ∃ C : ℝ, 1 ≤ C ∧
    ∀ t ∈ Icc a b,
      CovBound (S.base.metric a) (covCoefficient (S.base.metric a) (S.base.metric t)) K C ∧
      CovBound (S.base.metric a) (covCoefficient (S.base.metric t) (S.base.metric a)) K C ∧
      CovFirstOrderBound (S.base.metric a) (S.base.metric t) K C ∧
      (∀ u : CovectorField I M, CompactSmoothCovector u → ∀ x ∈ K,
        covectorGradient (S.base.metric a)
          (covAction (S.base.metric t) (S.base.metric a) u)
          (covAction (S.base.metric t) (S.base.metric a) u) x ≤
        C ^ 2 * (covPair (S.base.metric a) x (u x) (u x) +
          covectorGradient (S.base.metric a) u u x)) ∧
      (∀ x ∈ K, C⁻¹ ≤ density (S.base.metric a) (S.base.metric t) x ∧
        density (S.base.metric a) (S.base.metric t) x ≤ C)
/-- Pure product-rule estimate used under the actual spatial integral. -/
theorem first_order_square_bound {a b c d C : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hC : 0 ≤ C) (hac : a ≤ C * c) (hbd : b ≤ C * d) :
    (a + b)^2 ≤ 2 * C ^ 2 * (c ^ 2 + d ^ 2) := by
  have hsum : a+b ≤ C * (c + d) := by nlinarith
  have hsq : (a + b)^2 ≤ (C * (c + d))^2 :=
    (sq_le_sq₀ (add_nonneg ha hb) (mul_nonneg hC (add_nonneg hc hd))).mpr hsum
  nlinarith [sq_nonneg (c - d)]

end Pro.MovingMass
