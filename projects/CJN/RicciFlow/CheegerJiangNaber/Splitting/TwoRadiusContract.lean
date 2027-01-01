/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Splitting.Basic
import RicciFlow.CheegerJiangNaber.SmoothConfigurations

/-! Both directions of the two-radius splitting theorem, as open contracts.
The available large-ball theorem does not establish the radius-two converse. -/

noncomputable section
open Manifold Metric WithLp
open scoped Manifold ContDiff NNReal
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian.BonnetMyers
universe u

section Approximation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Actual compact closed-ball approximation by a Euclidean product with an
arbitrary pointed proper factor. The error is the absolute GH distance,
not an extra radius multiple. The factor is not assumed to be a cone. -/
def IsSmoothProductApproximation (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (k : ℕ) (r : ℝ≥0) (ε : ℝ) (p : M) : Prop :=
  letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  letI : PseudoMetricSpace M := g.toPseudoMetricSpace
  letI : MetricSpace M := .ofT0PseudoMetricSpace M
  letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  ∃ (Y : Type u) (_ : MetricSpace Y) (_ : ProperSpace Y) (y : Y),
    ghDistClosedBalls p (toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), y)) r < ε

end Approximation

/-- Theorem 4.11, including the stronger radius-two converse. The same
threshold works for every rank and manifold. No noncollapse or rank bound is
added. Both conclusions remain open; the known large-ball implication in
Remark 4.12 is recorded separately. -/
def TwoRadiusHarmonicSplittingTheorem (n : ℕ) : Prop :=
  ∀ hn : 0 < n, ∀ ε : ℝ, 0 < ε →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)]
      [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g) (p : M),
      letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by simp; omega⟩
      RicciBoundedBelow g (-((n : ℝ) - 1) * δ) → ∀ k : ℕ,
      (∀ u : Fin k → M → ℝ, IsHarmonicSplittingOnBall g u p 2 δ →
        IsSmoothProductApproximation g hg k 1 ε p) ∧
      (IsSmoothProductApproximation g hg k 2 δ p →
        ∃ u : Fin k → M → ℝ, IsHarmonicSplittingOnBall g u p 1 ε)

end CheegerJiangNaber
