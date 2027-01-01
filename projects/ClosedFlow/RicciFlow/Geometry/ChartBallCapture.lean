/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Distance.Basic
import DifferentialGeometry.Geometry.Metric.Pullback.Coefficients

/-! # Ball capture through an immersed coordinate ball

`ChartBallCaptureStatement E`: let `Φ : ℝ^d → M` (`d = dim M`) be smooth on an open set
containing `B̄(z, r)`, with `Φ^* g ≥ λ |·|²` on `B̄(z, r)`. Then every point of `M` at
`g`-distance `< √λ r` from `Φ z` is `Φ y` for some `y ∈ B̄(z, r)`. Injectivity of `Φ` is not
assumed, nor completeness of `g`.

This file records the statement (a named child): the path lifting through a local
diffeomorphism with a uniform metric lower bound.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff Manifold ENNReal

namespace RicciFlow.Geometry

open _root_.Manifold DifferentialGeometry DifferentialGeometry.Geometry

universe u uE

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Ball capture through an immersed coordinate ball.** For `Φ : ℝ^d → M` (`d = dim M`)
smooth on an open `U ⊇ B̄(z, r)` with `λ |v|² ≤ (Φ^* g)_y(v, v)` for `y ∈ B̄(z, r)`
(`λ > 0`), every `p ∈ M` with `d_g(Φ z, p) < √λ r` is `Φ y` for some `y ∈ B̄(z, r)`.

Source: the standard path lifting through local diffeomorphisms (e.g. do Carmo, Riemannian
Geometry, Ch. VII, Lemma 3.3, whose proof uses only the local diffeomorphism property and a
metric comparison); Hamilton, Amer. J. Math. 117 (1995), §2. True: take a `C¹` path `γ`
from `Φ z` to `p` of `g`-length `L < √λ r` (definition of `riemannianEDist`). By the inverse
function theorem (`d = dim M`, `dΦ_y` injective since `Φ^* g ≥ λ`), `Φ` is a local
diffeomorphism near each point of `B̄(z, r)`. Let `T` be the supremum of the times `t` for
which `γ|[0, t]` has a continuous lift `σ` through `Φ` starting at `z` and staying in the
open ball `B(z, r)`. On such a lift `λ |σ'|² ≤ |γ'|_g²`, so the Euclidean length of `σ|[0, t]`
is at most `L / √λ < r`; hence lifts on `[0, t]` lie in `B̄(z, L/√λ)`, a compact subset of
the open ball, lifts are unique there (local injectivity, connectedness), the lift on `[0, T)`
is Cauchy at `T`, and its limit `q ∈ B̄(z, L/√λ)` has `Φ q = γ(T)`. The local inverse of `Φ`
near `q` extends the lift beyond `T` unless `T = 1`. So `σ(1)` is defined and
`Φ (σ 1) = p`.

Off-route (false without `T2Space M`: on the line with two origins, the inclusion of one
copy has the other origin at distance `0`; use `ChartBallCaptureStatement'` and its proof
`chartBallCapture'` in `ChartBallCaptureProof.lean`). -/
def ChartBallCaptureStatement : Prop :=
  ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (Φ : EuclideanSpace ℝ (Fin d) → M)
    (U : Set (EuclideanSpace ℝ (Fin d))) (z : EuclideanSpace ℝ (Fin d)) (r lam : ℝ),
    d = Module.finrank ℝ E → IsOpen U → ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ Φ U → 0 < lam →
    Metric.closedBall z r ⊆ U →
    (∀ y ∈ Metric.closedBall z r, ∀ v,
      lam * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients g Φ y v v) →
    ∀ p : M, riemannianEDistOf (I := 𝓘(ℝ, E)) g (Φ z) p <
        ENNReal.ofReal (Real.sqrt lam * r) →
      ∃ y ∈ Metric.closedBall z r, Φ y = p

end RicciFlow.Geometry
