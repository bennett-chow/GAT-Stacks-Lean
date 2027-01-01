/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ReferenceUpperInputs

/-! # From the comparison on the resolution to both original metric carriers -/

noncomputable section

open Set Filter Manifold Bundle ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open scoped Topology ContDiff Manifold NNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Type*} [TopologicalSpace U] [ChartedSpace E U] [IsManifold 𝓘(ℂ, E) ∞ U]
    {V : Type} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {B : Type*} [TopologicalSpace B] [ChartedSpace K B] [IsManifold J ∞ B]

local notation "I" => 𝓘(ℝ, E)

/-- The resolution map and the smaller common labels need not be identified as
types. The time interval for the estimate on V is independent of all choices
of smaller label spaces. At time zero no transport of the restart is needed. -/
def CentralReference [ConnectedSpace V]
    (j : U → V) (f : U → B) (p : V → B)
    (Q : ℝ → SmoothRiemannianMetric I U) (g : ℝ → SmoothRiemannianMetric I V)
    (h : SmoothRiemannianMetric J B) : Prop :=
  DenseRange j → ContMDiff I I ∞ j → ContMDiff I J ∞ p → p ∘ j = f →
  (∀ x, Function.Injective (mfderiv I J f x)) →
  ∀ (T a κ : ℝ) (n : ℕ), 0 < T → 0 < a → 0 < n →
  (∀ t ∈ Ioc 0 T, nativeDiscPointIsometry (Q t) (g t) j) →
  (∀ t ∈ Ioc 0 T, 2 * κ * t < a / n →
    ∀ x v, (a / n - 2 * κ * t) * h.inner (f x) (mfderiv I J f x v)
      (mfderiv I J f x v) ≤ (Q t).inner x v v) →
  ∃ C : ℝ≥0, 0 < C ∧
    (∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x v,
      h.inner (p x) (mfderiv I J p x v) (mfderiv I J p x v) ≤
        (C : ℝ) ^ 2 * (g t).inner x v v) ∧
    (∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x y,
      (riemannianEDistOf h (p x) (p y)).toReal ≤
        (C : ℝ) * (riemannianEDistOf (g t) x y).toReal) ∧
    ∀ {D : Type} [TopologicalSpace D] [ChartedSpace E D] [IsManifold 𝓘(ℂ, E) ∞ D]
      [T2Space D] (l : D → V) (r : ℝ → SmoothRiemannianMetric I D),
      ContMDiff I I ∞ l → range l ⊆ range j → nativeDiscPointTransport l g r →
      HorizontalReference r

end MMPCheck.Projective
end
