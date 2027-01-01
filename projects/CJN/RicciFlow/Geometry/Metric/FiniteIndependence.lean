/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Topology.MetricSpace.GromovHausdorff
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Quantitative independence of finite metric configurations

For positive rank this is the finite-set GH separation in CJN Definition 4.4.
The tuple's observation ball and the scale in the separation estimate are
separate parameters; Definition 4.4 uses observation radius `2r`.
Rank zero is explicitly declared independent, avoiding an implicit use of
truncated subtraction to interpret a negative-dimensional Euclidean space.
Comparison tuples may repeat points, including the singleton model for rank one.
-/

noncomputable section
open Set Metric GromovHausdorff

namespace Metric
variable {X : Type*} [MetricSpace X]

/-- GH separation from all configurations in one fewer Euclidean dimension.
The rank-zero clause is an explicit convention. -/
def IsIndependentAtScale (k : ℕ) (α r : ℝ) (u : Fin (k + 1) → X) : Prop :=
  k = 0 ∨ ∀ v : Fin (k + 1) → EuclideanSpace ℝ (Fin (k - 1)),
    α * r ≤ ghDist (range u) (range v)

/-- Independence together with membership in a prescribed observation ball. -/
def IsIndependentTupleInBall (k : ℕ) (α r R : ℝ) (p : X)
    (u : Fin (k + 1) → X) : Prop :=
  (∀ i, u i ∈ ball p R) ∧ IsIndependentAtScale k α r u

theorem isIndependentAtScale_zero (α r : ℝ) (u : Fin 1 → X) :
    IsIndependentAtScale 0 α r u := Or.inl rfl

/-- Reducing a nonnegative-scale separation threshold preserves independence. -/
theorem IsIndependentAtScale.mono {k : ℕ} {α β r : ℝ} {u : Fin (k + 1) → X}
    (h : IsIndependentAtScale k β r u) (hαβ : α ≤ β) (hr : 0 ≤ r) :
    IsIndependentAtScale k α r u :=
  h.imp_right (fun H v => (mul_le_mul_of_nonneg_right hαβ hr).trans (H v))

/-- Enlarging only the observation ball leaves the separation scale unchanged. -/
theorem IsIndependentTupleInBall.mono_ball {k : ℕ} {α r R S : ℝ} {p : X}
    {u : Fin (k + 1) → X} (h : IsIndependentTupleInBall k α r R p u) (hRS : R ≤ S) :
    IsIndependentTupleInBall k α r S p u :=
  ⟨fun i => ball_subset_ball hRS (h.1 i), h.2⟩

end Metric
