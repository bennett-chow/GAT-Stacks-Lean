/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Inputs
import RicciFlow.CheegerJiangNaber.Strata.Definitions

/-! Theorem 4.3 as an open contract on an actual noncollapsed smooth presentation. -/

noncomputable section
open Manifold Metric Set
open scoped Manifold ContDiff NNReal
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian.BonnetMyers CheegerGromovCompactness
universe u

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2
  PointedRiemannianManifold.t2TangentBundle

/-- Uniform Euclidean symmetry of every positive subball in B3 from symmetry
of B4. The presentation retains actual unit-volume noncollapse and the stronger
small Ricci lower bound on each manifold. Since delta<=1, the normalized Ricci
bound in the presentation adds no geometric restriction. This proposition is
open; it assumes neither regularity nor symmetry of any subball. -/
def EuclideanSubballSymmetryTheorem (n : ℕ) (v : ℝ) : Prop :=
  0 < n → 0 < v → ∀ ε : ℝ, 0 < ε →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∀ (X : Type u) [MetricSpace X] [ProperSpace X] (p : X),
    ∀ P : NoncollapsedRicciLimitPresentation n v X p,
      (∀ i : ℕ, RicciBoundedBelow (P.manifolds i).metric (-((n : ℝ) - 1) * δ)) →
      IsQuantitativelySymmetric n δ 4 p →
      ∀ x : X, ∀ r : ℝ≥0, 0 < r → ball x (r : ℝ) ⊆ ball p 3 →
        IsQuantitativelySymmetric n ε r x

end CheegerJiangNaber
