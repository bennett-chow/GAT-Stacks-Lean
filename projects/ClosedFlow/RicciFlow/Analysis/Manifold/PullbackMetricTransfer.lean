/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-! # Transfer of chartwise metric convergence to pullbacks by a smooth map

Let maps `φ i : N → M i` into Riemannian manifolds `(M i, h i)` be smooth on open sets `D i`
exhausting `N`, and suppose that in every chart `c` of `N` the pulled back metrics
`(φ i ∘ c⁻¹)^* h i` converge to `(c⁻¹)^* g` uniformly on compact sets of `c.target` and on
unit vectors. Then for every map `Φ : F → N` smooth on an open set `U`, the pullbacks
`(φ i ∘ Φ)^* h i` converge to `Φ^* g` uniformly on compact subsets of `U`, relative to `‖v‖²`.

This file records the generic statement `PullbackMetricTransferStatement` (an open child).
-/

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Manifold

universe v w

/-- **Child (pullback metric transfer).** True: fix `K ⊆ U` compact. Each `p ∈ K` has a
compact neighbourhood `B ⊆ U` with `Φ B ⊆ c.source` for `c` the chart at `Φ p`, and the
derivative of the smooth map `c ∘ Φ` is bounded by some `C` on `B`. Near `p`,
`φ i ∘ Φ = (φ i ∘ c⁻¹) ∘ (c ∘ Φ)` and `Φ = c⁻¹ ∘ (c ∘ Φ)`, so by the chain rule (`φ i ∘ c⁻¹`
is differentiable on the compact `c (Φ B)` once `Φ B ⊆ D i`, which holds eventually by the
exhaustion) both quadratic forms at `v` are the chart forms at `w = d(c ∘ Φ) v`. By
bilinearity, the hypothesis at `w / ‖w‖` gives the error bound `ε C² ‖v‖²`. Finitely many
such `B` cover `K`. -/
def PullbackMetricTransferStatement : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (G : Type v) [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (n : ℕ) (N : Type w) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] (g : SmoothRiemannianMetric (𝓡 n) N)
    (M : ℕ → Type w) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace G (M i)]
    [∀ i, IsManifold 𝓘(ℝ, G) ∞ (M i)] (h : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, G) (M i))
    (φ : ∀ i, N → M i) (D : ℕ → Set N),
    (∀ i, IsOpen (D i)) → (∀ K : Set N, IsCompact K → ∀ᶠ i in atTop, K ⊆ D i) →
    (∀ i, ContMDiffOn (𝓡 n) 𝓘(ℝ, G) ∞ (φ i) (D i)) →
    (∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) N, ∀ K ⊆ c.target, IsCompact K →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ z ∈ K, ∀ v w : EuclideanSpace ℝ (Fin n),
        ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
        |(h i).inner (φ i (c.symm z)) (mfderiv (𝓡 n) 𝓘(ℝ, G) (φ i ∘ c.symm) z v)
            (mfderiv (𝓡 n) 𝓘(ℝ, G) (φ i ∘ c.symm) z w) -
          g.inner (c.symm z) (mfderiv (𝓡 n) (𝓡 n) c.symm z v)
            (mfderiv (𝓡 n) (𝓡 n) c.symm z w)| ≤ ε) →
    ∀ (Φ : F → N) (U : Set F), IsOpen U → ContMDiffOn 𝓘(ℝ, F) (𝓡 n) ∞ Φ U →
    ∀ K ⊆ U, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ p ∈ K, ∀ v : F,
      |(h i).inner (φ i (Φ p)) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) (φ i ∘ Φ) p v)
          (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) (φ i ∘ Φ) p v) -
        g.inner (Φ p) (mfderiv 𝓘(ℝ, F) (𝓡 n) Φ p v) (mfderiv 𝓘(ℝ, F) (𝓡 n) Φ p v)| ≤
        ε * ‖v‖ ^ 2

end RicciFlow.Analysis.Manifold
