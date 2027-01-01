/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Laplacian.Rough
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Norm
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra

/-!
# The commutator `Δ∇²f - ∇²Δf`

For a smooth function `f` on a Riemannian manifold, `h = ∇²f`, in an orthonormal basis `(e_a)`,

`(Δ h)_{ij} = (∇²Δf)_{ij} - 2 R_{kijl} h_{kl} + R_{il} h_{jl} + R_{jl} h_{il}
  + (∇_i R_{jl} + ∇_j R_{il} - ∇_l R_{ij}) ∇_l f`,

with `R_{kijl} = Rm(e_k, e_i, e_j, e_l)`, `Rm(X, Y, Z, W) = g(R(X, Y) Z, W)`, and
`R_{ij} = Ric(e_i, e_j) = Σ_k R_{kijk}`. It follows from the Ricci identities for `df` and for
`∇²f` and the contracted second Bianchi identity.

* `HessianLaplacianCommutatorStatement`: this formula, as a statement.
-/

open Set Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Geometry.HessianEvolution

universe u uE

/-- **The commutator of the rough Laplacian with the Hessian**, in an orthonormal basis:
`(Δ∇²f)_{ij} = (∇²Δf)_{ij} - 2 R_{kijl} h_{kl} + R_{il} h_{jl} + R_{jl} h_{il}
  + (∇_i R_{jl} + ∇_j R_{il} - ∇_l R_{ij}) f_l`, `h = ∇²f`. Here `Δ∇²f` is the metric trace of
the first two slots of `∇²(∇²f)`. -/
def HessianLaplacianCommutatorStatement : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (x : M) (n : ℕ) (b : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) x)),
    (∀ i j, g.inner x (b i) (b j) = if i = j then (1 : ℝ) else 0) →
    ∀ i j : Fin n,
      metricTrace0S2TensorInBasis b (identityInvMetric (Idx := Fin n))
          (covStep g 3 (covStep g 2 (hessianSec (metricCov g) (metricCov_smooth g) f hf)) x)
          (vec2 (b i) (b j)) =
        hessTensorAt g (laplacian (metricCov g) g f) x (vec2 (b i) (b j)) -
          2 * ∑ k, ∑ l, curvCovDeriv g 0 x (vec4 (b k) (b i) (b j) (b l)) *
            hessianSec (metricCov g) (metricCov_smooth g) f hf x (vec2 (b k) (b l)) +
          ∑ l, (metricRicci g x (vec2 (b i) (b l)) *
              hessianSec (metricCov g) (metricCov_smooth g) f hf x (vec2 (b j) (b l)) +
            metricRicci g x (vec2 (b j) (b l)) *
              hessianSec (metricCov g) (metricCov_smooth g) f hf x (vec2 (b i) (b l))) +
          ∑ l, (totalNabla0SFun 2 (metricCov g) (metricRicci g) x
                (Fin.cons (b i) (vec2 (b j) (b l))) +
              totalNabla0SFun 2 (metricCov g) (metricRicci g) x
                (Fin.cons (b j) (vec2 (b i) (b l))) -
              totalNabla0SFun 2 (metricCov g) (metricRicci g) x
                (Fin.cons (b l) (vec2 (b i) (b j)))) *
            mvfderiv (I := 𝓘(ℝ, E)) f x (b l)

end RicciFlow.Geometry.HessianEvolution
