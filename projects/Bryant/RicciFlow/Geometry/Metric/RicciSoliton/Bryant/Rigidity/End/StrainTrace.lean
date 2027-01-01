/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.MixedTransport
import DifferentialGeometry.Geometry.Connection.DivergenceCovariantTrace
import DifferentialGeometry.Geometry.Operator.Laplacian.Rough

/-! # Tracing the strain of a smooth vector field

The trace below contracts the tensor against the inverse Riemannian metric. The basis used
to carry out the contraction can be any basis of the tangent space.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.PDE.RicciFlow.Pullback
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Tensor0SBundle

namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The genuine inverse-metric trace of a strain equals twice the Riemannian divergence.
The tensor realization `h` is tied to `W` on both input slots at the evaluation point. -/
theorem trace_strain_eq_two_divergence (g : SmoothRiemannianMetric I M)
    (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M)
    (h : Tensor0SSpace 2 I x)
    (hh : ∀ u v, h (vec2 (I := I) u v) = lieDerivMetric g W x u v) :
    metricTracePair0SAt g h = 2 * divergenceG g W x := by
  classical
  let e := Module.finBasis ℝ (TangentSpace I x)
  let G := basisInvMetric g x e
  have hG := basisInvMetric_isInverse g x e
  let A := ((LeviCivita g) W x).toLinearMap
  have htr := linearMap_trace_eq_sum_inv_inner_apply g x e G hG A
  have hdiv : divergenceG g W x = LinearMap.trace ℝ _ A :=
    divergence_g_eq_leviCivita_divergence_of_isInteriorPoint g W
      BoundarylessManifold.isInteriorPoint
  let U i j := G i j * g.inner x (A (e i)) (e j)
  have hsum : ∑ i, ∑ j, U i j = LinearMap.trace ℝ _ A := htr.symm
  have hentry (i j) : G i j * h (vec2 (I := I) (e i) (e j)) = U i j + U j i := by
    rw [hh, cartan_formula_for_lie_deriv_metric, mul_add]
    congr 1
    change G i j * g.inner x (e i) (A (e j)) = G j i * g.inner x (A (e j)) (e i)
    rw [show G i j = G j i from basisInvMetric_symm g x e i j, g.symm x (e i) (A (e j))]
  rw [metricTracePair0SAt_eq_sum_basis g e G hG, hdiv]
  simp only [hentry, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => U j i), hsum, two_mul]

end BryantBlueprint
