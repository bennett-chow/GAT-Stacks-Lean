/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Comparison.Frame
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.IntrinsicShell
import Mathlib.Analysis.Normed.Lp.lpSpace

/-! # The geometric supremum norm on compact levels

In the blow-down argument the Ricci coefficient must be common to all points
of a potential level. Orthonormal components embed the restriction of a smooth
covariant tensor into a single normed space for the whole level. Only the
intrinsic tensor norm enters the estimates. The frames need no regularity
because the norm on this space is the bounded-family supremum norm. -/

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor.RSTensor
open BryantBlueprint

namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
local notation "Cov" => Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) ∞

private def frame (g : SmoothRiemannianMetric I₄ M) (x : M) :
    Module.Basis (Fin 4) ℝ (TangentSpace I₄ x) :=
  (BryantComparison.exists_frame g x finrank_euclideanSpace_fin).choose

private def components (g : SmoothRiemannianMetric I₄ M) (x : M) {k : ℕ}
    (A : Tensor0SSpace k I₄ x) : EuclideanSpace ℝ (Fin k → Fin 4) :=
  WithLp.toLp 2 (component0S (frame g x) A)

private theorem components_norm (g : SmoothRiemannianMetric I₄ M) (x : M) {k : ℕ}
    (A : Tensor0SSpace k I₄ x) :
    ‖components g x A‖ = Real.sqrt (normSq0S g x k A) := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    normSq0S_identity_eq_sum_sq g x k (frame g x)
      (metricInverseInBasis_of_orthonormal g (frame g x)
        (BryantComparison.exists_frame g x finrank_euclideanSpace_fin).choose_spec)]
  rfl

/-- Bounded families of orthonormal covariant components over a level. -/
abbrev LevelSpace {P : Type*} (S : Set P) (k : ℕ) :=
  lp (fun _ : S => EuclideanSpace ℝ (Fin k → Fin 4)) ∞

/-- The tensor on the whole compact level with the intrinsic supremum norm. -/
def levelSection (g : SmoothRiemannianMetric I₄ M) {k : ℕ} (S : Set M) (hS : IsCompact S)
    (A : Cov k) : LevelSpace S k :=
  ⟨fun x => components g x.val (A x.val), by
    apply memℓp_infty
    obtain ⟨B, hB⟩ := hS.bddAbove_image (normSq0S_smooth g A).continuous.sqrt.continuousOn
    exact ⟨B, fun y hy => by
      obtain ⟨x, rfl⟩ := hy
      change ‖components g x.val (A x.val)‖ ≤ B
      rw [components_norm]
      exact hB (mem_image_of_mem _ x.property)⟩⟩

/-- Geometric characterization of the level norm, also for an empty level. -/
theorem levelSection_norm_le_iff (g : SmoothRiemannianMetric I₄ M) {k : ℕ} (S : Set M)
    (hS : IsCompact S) (A : Cov k) {B : ℝ} (hB : 0 ≤ B) :
    ‖levelSection g S hS A‖ ≤ B ↔ ∀ x ∈ S, Real.sqrt (normSq0S g x k (A x)) ≤ B := by
  constructor
  · intro ha x hx
    exact (components_norm g x (A x)).symm.le.trans
      ((lp.norm_apply_le_norm ENNReal.top_ne_zero (levelSection g S hS A) ⟨x, hx⟩).trans ha)
  · intro ha
    apply lp.norm_le_of_forall_le hB
    exact fun x => (components_norm g x.val (A x.val)).le.trans (ha _ x.property)

/-- Subtraction of one tensor mode, with the same real coefficient at every point. -/
theorem levelSection_sub_smul (g : SmoothRiemannianMetric I₄ M) {k : ℕ} (S : Set M)
    (hS : IsCompact S) (A B : Cov k) (c : ℝ) :
    levelSection g S hS (A - c • B) = levelSection g S hS A - c • levelSection g S hS B := by
  ext x slots
  rfl

end BryantLaw
