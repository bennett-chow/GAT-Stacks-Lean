/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.LastCoordinate
import RicciFlow.CheegerNaber2015.Transformation.ImprovingReference
import RicciFlow.CheegerNaber2015.Transformation.TriangularScale

/-!
# Full corrections before changing reference coordinates

The inductive prefix normalizations may change the radius-two coordinates.
Extending that change, applying the last-coordinate theorem, and composing
the two triangular transformations gives splittings of the original family.
-/

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory Matrix

namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
universe u

/-- Positive triangular prefix normalizations, the original splitting family and
the geometric scale bound imply existence of arbitrarily accurate full triangular
normalizations on each fixed ball. All tolerances are chosen before the geometry. -/
theorem exists_pos_expanding_full_correction (hn : 2 ≤ Module.finrank ℝ E)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ η ≤ 1 ∧
    ∀ {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
      [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle I (M i))]
      [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
      {g : ∀ i, SmoothRiemannianMetric I (M i)} {o : ∀ i, M i} {scale : ℕ → ℝ}
      {v : ∀ i, Fin (k + 1) → M i → ℝ} {B : ℕ → ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
      (h : IsExpandingSplittingFamily g o scale v B η) (C : ℕ → Matrix (Fin k) (Fin k) ℝ),
      (∀ᶠ i in atTop, (C i).IsLowerTriangular ∧ ∀ a, 0 < C i a a) →
      HasImprovingReferenceSplittings g o (fun i a y => ∑ b, C i a b * v i b.castSucc y) →
      ∀ {δ : ℕ → ℝ}, (∀ i, 0 ≤ δ i) → Tendsto δ atTop (𝓝 0) →
      (∀ i, h.singularScale i (δ i) ≤ 1) →
      ∀ R : ℝ, 0 < R → ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop,
        ∃ A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ, A.IsLowerTriangular ∧
          (∀ j, 0 < A j j) ∧
          IsComponentSplittingOnBall (g i) (fun a y => ∑ b, A a b * v i b y) (o i) R e := by
  obtain ⟨η₁, h₁, h₁ε, _, hlast⟩ :=
    exists_pos_last_coordinate_correction_of_improving_prefix (I := I) hn k hε
  obtain ⟨η, hη, hη₁, hη1, hchange⟩ :=
    exists_pos_expanding_reference_with_improving_prefix (I := I) k h₁
  refine ⟨η, hη, hη₁.trans h₁ε, hη1, ?_⟩
  intro M _ _ _ _ _ _ _ g o scale v B h C hC hp δ hδ hδzero hs R hR e he
  obtain ⟨D, B', hD, hw, hp'⟩ := hchange h C hC hp
  have hs' (i : ℕ) : hw.singularScale i (δ i) ≤ 1 := by
    have hh := harmonicMapSingularScale_matrix_rows (o i) (δ i) (1 / (2 * scale i))
      ((h.complete i).isCompact_closure_ball (o i) _) (h.harmonic_near_cap i)
      (D i) (hD i).1 (hD i).2
    exact hh.le.trans (hs i)
  have hc := hlast hw hp' hδ hδzero hs' R hR e he
  filter_upwards [hc] with i hi
  apply (exists_componentSplitting_triangular_matrix_iff (v i) (D i) (hD i).1 (hD i).2).mp
  exact ⟨_, hi⟩

end DifferentialGeometry
