/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.HamiltonChartChildren

/-! # Curvature derivatives are bounded by coordinate jets

The statement `ChartCurvDerivJetBoundStatement E`: for a metric `h` on `M` (`d = dim M`) and
`Φ : ℝ^d → M` smooth on an open `U ∋ z`, if the pulled back coefficients `G = Φ^* h` satisfy
`G(z) ≥ λ` and `‖∂^j G(z)‖ ≤ B` for `j ≤ m + 2`, then `|∇^m Rm|_h(Φ z) ≤ C(d, m, λ, B)`.

This file records the statement only (a named child). It is the converse direction of
Hamilton's coordinate lemma (`ChartRicciDerivativeGrowthStatement`): there coordinate
derivatives are bounded through curvature derivatives, here curvature derivatives through
coordinate derivatives.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology Manifold

namespace RicciFlow.Analysis.Heat.HamiltonChart

open _root_.Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness

universe u uE

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Curvature derivatives from coordinate jets.** For `Φ : ℝ^d → M` smooth on an open
`U ∋ z` (`d = dim M`), with `G = Φ^* h` (`pullbackMetricCoefficients h Φ`), `G(z) ≥ λ` and
`‖∂^j G(z)‖ ≤ B` for `j ≤ m + 2`, the norm `|∇^m Rm|_h(Φ z)` is at most a constant depending
only on `d, m, λ, B`.

Source: the classical local formulas; e.g. Hamilton, A compactness property for solutions of
the Ricci flow, Amer. J. Math. 117 (1995), §2, and Chow et al., The Ricci flow: techniques and
applications I, Ch. 3. True: by `G(z) ≥ λ` the differential `dΦ_z` is injective, so with
`d = dim M` the map `Φ` is a local diffeomorphism near `z` and `Φ^*(∇^m Rm_h) = ∇^m Rm_G`.
In the coordinates of `ℝ^d`, the components of `∇^m Rm_G` at `z` are universal polynomials
in `G(z)⁻¹` and `∂^{≤ m + 2} G(z)`; `‖G(z)⁻¹‖ ≤ 1/λ`, and the `G(z)`-norm of a tensor is at
most `λ^{-(m+4)/2}` times the Euclidean norm of its components (up to a dimensional factor).
Refutation check: the bound needs the lower bound `λ` (a degenerating `G` with bounded jets
can have unbounded curvature) and the order `m + 2` (`∇^m Rm` involves `∂^{m+2} G`); both
are hypotheses, and `C` may depend on them. -/
def ChartCurvDerivJetBoundStatement : Prop :=
  ∀ (d m : ℕ) (lam B : ℝ), 0 < lam → ∃ C : ℝ,
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [T2Space M] [CompactSpace M] (h : SmoothRiemannianMetric 𝓘(ℝ, E) M)
      (Φ : EuclideanSpace ℝ (Fin d) → M) (U : Set (EuclideanSpace ℝ (Fin d)))
      (z : EuclideanSpace ℝ (Fin d)),
      d = Module.finrank ℝ E → IsOpen U → ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ Φ U → z ∈ U →
      (∀ v, lam * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients h Φ z v v) →
      (∀ j ≤ m + 2, ‖iteratedFDeriv ℝ j (pullbackMetricCoefficients h Φ) z‖ ≤ B) →
      curvDerivNorm m h (Φ z) ≤ C

end RicciFlow.Analysis.Heat.HamiltonChart
