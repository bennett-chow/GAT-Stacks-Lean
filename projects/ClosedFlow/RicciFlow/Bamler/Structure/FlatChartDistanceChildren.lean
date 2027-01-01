/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.FlatIsometricActionGeneratorChildren

/-! # Children of (β1a-1a), flat charts are distance-Euclidean

The frozen (β1a-1a) `FlatChartDistanceStatement` (`FlatIsometricActionGeneratorChildren.lean`)
is closed in `FlatChartDistanceProof.lean` over one child, the differential-geometric core:

* (β1a-1a-i) `FlatIsometricChartStatement`: on a flat Riemannian manifold every point has a
  smooth chart in which the metric is the Euclidean metric, `g = Ψ^* δ` on the chart source.

The passage from `g = Ψ^* δ` to the equality of distances (localisation of `riemannianEDistOf` to
the chart source and target, and the convex target) is proved there with no further input.

## Recon (library)

The dependency proves that the exponential map of a *complete* flat metric is a local isometry
(`expMapIntrinsic_mfderiv_inner_of_radial_curvature_zero`, `RadialFlat.lean`; also Cartan's
`modelAtlas_of_riemannOp_eq_smul`), but every such result assumes `CompleteSpace M` with the
Riemannian `EMetric` instance. The normal charts `normalChartAt` are only `C¹` and use the model
identification of `T_pM`, not a `g`-orthonormal frame. No local (incomplete) flat-chart theorem
exists.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal NNReal Topology RealInnerProductSpace
universe u
namespace RicciFlow.Bamler.Structure

/-- **Child (β1a-1a-i, generic): flat metrics are locally Euclidean (Riemann).** On a flat
Riemannian manifold every point has a smooth chart `Ψ` with `g = Ψ^* δ` on its source:
`g_y(v, w) = ⟨dΨ_y v, dΨ_y w⟩`.

*Route.* Vanishing curvature gives a local parallel orthonormal frame near `x₀`; its dual coframe
is closed (the Levi-Civita connection is torsion-free), so locally `θⁱ = dxⁱ`, and `x = (xⁱ)` is
the chart (`C^∞` by the inverse function theorem). Equivalently: the framed exponential map at
`x₀` is a local isometry (Jacobi fields along radial geodesics are linear), smooth, with
invertible differential at `0`. Locally one may also extend the metric pulled back to a small
ball to a complete metric on `ℝ^d` and apply the dependency's complete-flat results
(`expMapIntrinsic_mfderiv_inner_of_radial_curvature_zero` only needs curvature zero along the
radial geodesic).

*Refute verdict.* True (Riemann's theorem; local, no completeness). Not vacuous (`ℝ^d`, the
identity chart). -/
def FlatIsometricChartStatement : Prop :=
  ∀ (d : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (M : Type u)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] (g : SmoothRiemannianMetric (𝓡 d) M),
    (∀ x, metricRm04At g x = 0) →
    ∀ x₀ : M, ∃ Ψ : PartialDiffeomorph (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) M
        (EuclideanSpace ℝ (Fin d)) ∞,
      x₀ ∈ Ψ.source ∧
        ∀ y ∈ Ψ.source, ∀ v w : TangentSpace (𝓡 d) y,
          g.inner y v w =
            @inner ℝ (EuclideanSpace ℝ (Fin d)) _
              (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ y v)
              (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ y w)

end RicciFlow.Bamler.Structure
