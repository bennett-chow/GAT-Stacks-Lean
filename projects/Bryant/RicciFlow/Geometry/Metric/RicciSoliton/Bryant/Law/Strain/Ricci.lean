/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.RicciSoliton.WeightedRicci
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.StabilityTrace

/-! # The Ricci tensor in the steady stability equation

The pinned development proves the weighted Ricci equation intrinsically. Here we identify
its curvature contraction with the contraction used in the Bryant uniqueness argument,
on arbitrary tangent vectors and in any orthonormal basis.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle

namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Raising one index of the Ricci tensor in an orthonormal basis. -/
theorem ricEndoRaisedFib_eq_sum_orthonormal (g : SmoothRiemannianMetric I M)
    (x : M) {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (y : TangentSpace I x) :
    ricEndoRaisedFib g x y = ∑ j, ricciTensor g x y (e j) • e j := by
  classical
  conv_lhs => rw [← e.sum_repr (ricEndoRaisedFib g x y)]
  apply Finset.sum_congr rfl
  intro j _
  rw [basis_repr_eq_sum_inv_inner g x e _ (metricInverseInBasis_of_orthonormal g e he)]
  simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, inner_ricEndoRaisedFib]

/-- The curvature contraction of Ricci evaluated on two unrestricted tangent vectors. -/
theorem curvatureRicciContractionAt_eq_stability_sum (g : SmoothRiemannianMetric I M)
    (x : M) {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (u v : TangentSpace I x) :
    curvatureRicciContractionAt g x (vec2 (I := I) u v) =
      ∑ i, ∑ j, metricRm04StandardAt g x u (e i) (e j) v *
        metricRicciAt g x (vec2 (I := I) (e i) (e j)) := by
  classical
  rw [curvatureRicciContractionAt_apply_eq_sum_orthonormalBasis g x e he, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  let L := (metricRm04At g x).toMultilinearMap.toLinearMap
    (vec4 (I := I) 0 u v (e j)) (0 : Fin 4)
  have hL (y : TangentSpace I x) : L y = metricRm04StandardAt g x y u v (e j) := rfl
  rw [← hL, ricEndoRaisedFib_eq_sum_orthonormal g x e he, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, hL, smul_eq_mul, metricRicciAt_apply_eq_ricciTensor, ricciTensor_symm g x (e j)]
  have h₁ := rm04InputSkewAt_of_leviCivita_realizes (I := I) g (metricRm04 g)
    (metricCurvatureSections g).rm04Realizes u (e i) v (e j)
  have h₂ := rm04OutputSkewAt_of_leviCivita_realizes (I := I) g (metricRm04 g)
    (metricCurvatureSections g).rm04Realizes u (e i) v (e j)
  change metricRm04StandardAt g x (e i) u v (e j) = -metricRm04StandardAt g x u (e i) v (e j) at h₁
  change metricRm04StandardAt g x u (e i) v (e j) = -metricRm04StandardAt g x u (e i) (e j) v at h₂
  rw [h₁, h₂, neg_neg, mul_comm]

/-- The Ricci tensor solves precisely the same homogeneous stability equation as the
corrected Lie strain on a steady gradient Ricci soliton. -/
theorem steadyStabilityEquation_metricRicci {g : SmoothRiemannianMetric I M}
    {p : C^∞⟮I, M; ℝ⟯} (h : gradientRicciSoliton g p 0) :
    SteadyStabilityEquation g p (metricRicci g) := by
  intro x n e he u v
  rw [gradientRicciSoliton_weightedRoughLaplacian_ricci h, zero_smul, zero_sub]
  rw [Tensor0SSpace.neg_apply, two_smul, Tensor0SSpace.add_apply,
    curvatureRicciContractionAt_eq_stability_sum g x e he]
  change -(_ + _) = -2 * ∑ i, ∑ j, metricRm04StandardAt g x u (e i) (e j) v *
    metricRicciAt g x (vec2 (I := I) (e i) (e j))
  ring

end BryantBlueprint
