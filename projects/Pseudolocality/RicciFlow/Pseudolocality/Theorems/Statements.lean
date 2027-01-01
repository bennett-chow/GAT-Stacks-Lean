/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import RicciFlow.Geometry.Comparison.Isoperimetry.Local
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-!
# Exact pseudolocality endpoint propositions

These are mathematical statements, not proofs of pseudolocality. The universal
constants precede the manifold, flow, radius and flow-dependent curvature bound.
The duration parameter ε is independent of the universal spatial parameter e.
The closed case has no extra completeness or curvature-bound hypothesis.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry.Flow RicciFlow.Geometry.Comparison.Isoperimetry
open scoped Manifold ContDiff ENNReal
universe u
namespace RicciFlow.Pseudolocality

section GeometricData
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Full curvature tensor norm in the actual metric, not an operator norm. -/
def curvatureNorm (g : SmoothRiemannianMetric I M) (x : M) : ℝ :=
  Real.sqrt (normSq0S g x 4 (metricRm04At g x))

/-- One curvature bound over the whole time interval, allowed to depend on the flow. -/
def UniformCurvatureBound (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ J, ∀ x, curvatureNorm (g t) x ≤ C

/-- Initial scalar lower bound and source C1 isoperimetry on the same actual ball. -/
def InitialGeometry (g : SmoothRiemannianMetric I M) (p : M) (r δ : ℝ) : Prop :=
  (∀ x ∈ riemannianBallOf g p r, -(1 / r ^ 2) ≤ metricScalarAt g x) ∧
    AlmostEuclideanOn g δ (riemannianBallOf g p r)

/-- The source P+ estimate on the entire stated positive-time moving-ball region. -/
def EstimatePlus (g : ℝ → SmoothRiemannianMetric I M) (p : M) (r ε e a : ℝ) : Prop :=
  ∀ t ∈ Ioc 0 ((ε * r) ^ 2), ∀ x ∈ riemannianBallOf (g t) p (e * r),
    curvatureNorm (g t) x ≤ a / t + 1 / (e * r) ^ 2

/-- The P0 consumer estimate; its universal constants may differ from those of P+. -/
def EstimateZero (g : ℝ → SmoothRiemannianMetric I M) (p : M) (r ε e a : ℝ) : Prop :=
  ∀ t ∈ Ioc 0 ((ε * r) ^ 2), ∀ x ∈ riemannianBallOf (g t) p (e * r),
    curvatureNorm (g t) x ≤ a / t
end GeometricData

/-- Complete-manifold P+ contract. Its proof is in the corresponding endpoint module. -/
def CompletePseudolocalityPlus (n : ℕ) (a : ℝ) : Prop :=
  ∃ δ e : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < e ∧ e ≤ 1 ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
      [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M)
      (p : M) (r ε : ℝ), 0 < r → 0 < ε → ε ≤ e →
      IsRicciFlowOn g (Icc 0 ((ε * r) ^ 2)) →
      (∀ t ∈ Icc 0 ((ε * r) ^ 2), RiemannianMetricComplete (g t)) →
      UniformCurvatureBound g (Icc 0 ((ε * r) ^ 2)) →
      InitialGeometry (g 0) p r δ → EstimatePlus g p r ε e a

/-- Closed-manifold P+ contract. Compactness replaces, rather than supplements,
completeness and uniform curvature boundedness.
Its proof is in the corresponding endpoint module. -/
def ClosedPseudolocalityPlus (n : ℕ) (a : ℝ) : Prop :=
  ∃ δ e : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < e ∧ e ≤ 1 ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M]
      (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M)
      (p : M) (r ε : ℝ), 0 < r → 0 < ε → ε ≤ e →
      IsRicciFlowOn g (Icc 0 ((ε * r) ^ 2)) →
      InitialGeometry (g 0) p r δ → EstimatePlus g p r ε e a

/-- Complete-manifold P0 contract. Its proof is in the corresponding endpoint module. -/
def CompletePseudolocalityZero (n : ℕ) (a : ℝ) : Prop :=
  ∃ δ e : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < e ∧ e ≤ 1 ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
      [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M)
      (p : M) (r ε : ℝ), 0 < r → 0 < ε → ε ≤ e →
      IsRicciFlowOn g (Icc 0 ((ε * r) ^ 2)) →
      (∀ t ∈ Icc 0 ((ε * r) ^ 2), RiemannianMetricComplete (g t)) →
      UniformCurvatureBound g (Icc 0 ((ε * r) ^ 2)) →
      InitialGeometry (g 0) p r δ → EstimateZero g p r ε e a

/-- Closed-manifold P0 contract. Its proof is in the corresponding endpoint module. -/
def ClosedPseudolocalityZero (n : ℕ) (a : ℝ) : Prop :=
  ∃ δ e : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < e ∧ e ≤ 1 ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M]
      (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M)
      (p : M) (r ε : ℝ), 0 < r → 0 < ε → ε ≤ e →
      IsRicciFlowOn g (Icc 0 ((ε * r) ^ 2)) →
      InitialGeometry (g 0) p r δ → EstimateZero g p r ε e a

/-- The full closed-manifold headline, including the dimension and coefficient
range. Its theorem is in the corresponding endpoint module. -/
def closedPseudolocalityStatement : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ a : ℝ, 0 < a → ClosedPseudolocalityPlus.{u} n a

/-- The full complete-manifold headline, including the dimension and coefficient
range. Its theorem is in the corresponding endpoint module. -/
def completePseudolocalityStatement : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ a : ℝ, 0 < a → CompletePseudolocalityPlus.{u} n a

/-- The full closed P0 consumer statement, proved in Theorems.Closed. -/
def closedPurePseudolocalityStatement : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ a : ℝ, 0 < a → ClosedPseudolocalityZero.{u} n a

/-- The full complete P0 consumer statement, proved in Theorems.Complete. -/
def completePurePseudolocalityStatement : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ a : ℝ, 0 < a → CompletePseudolocalityZero.{u} n a

end RicciFlow.Pseudolocality
