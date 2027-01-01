/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.WeightedTensorTrace
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback

/-! # The trace of the steady stability equation

In a metric-orthonormal frame the curvature action is
`Rm(h)(u,v) = ∑ᵢⱼ Rm(u,eᵢ,eⱼ,v) h(eᵢ,eⱼ)`, where
`Rm(u,v,w,z) = g(z,R(u,v)w)`. This convention gives the positive Ricci reaction.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle

namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local notation "TwoField" =>
  Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := ∞) 2

/-- The steady stability equation `Δ_p h + 2 Rm(h) = 0` in every metric-orthonormal
frame, evaluated on arbitrary tangent vectors. -/
def SteadyStabilityEquation (g : SmoothRiemannianMetric I M)
    (p : C^∞⟮I, M; ℝ⟯) (h : TwoField) : Prop :=
  ∀ (x : M) {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace I x)),
    (∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) →
    ∀ u v : TangentSpace I x,
      weightedRoughLaplacian0S g p h x (vec2 (I := I) u v) = -2 *
        ∑ i, ∑ j, metricRm04StandardAt g x u (e i) (e j) v *
          h x (vec2 (I := I) (e i) (e j))

/-- Frame contraction of the Riemann tensor recovers the actual Ricci tensor. -/
theorem sum_orthonormal_curvature_eq_ricci (g : SmoothRiemannianMetric I M)
    (x : M) {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) (v w : TangentSpace I x) :
    ∑ i, metricRm04StandardAt g x (e i) v w (e i) = ricciTensor g x v w := by
  rw [ricciTensor_apply, linearMap_trace_eq_sum_inv_inner_apply g x e _
    (metricInverseInBasis_of_orthonormal g e he)]
  simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro i _
  rw [CheegerGromovCompactness.metricRm04StandardAt_eq_inner_riemannOp, ricciEndo_apply,
    g.symm x (e i)]

/-- Law's steady stability equation implies the negative twice Ricci–strain pairing for
the scalar drift Laplacian of the genuine metric trace. -/
theorem weightedLaplacian_trace_of_steady_stability (g : SmoothRiemannianMetric I M)
    (p : C^∞⟮I, M; ℝ⟯) (h : TwoField) (hh : SteadyStabilityEquation g p h) (x : M) :
    weightedLaplacian g p (tensorTrace g h) x = -2 * inner0S g x 2 (metricRicciAt g x) (h x) := by
  classical
  obtain ⟨e, he⟩ := Tensor0SBundle.exists_orthonormal_basis g x
  have hInv := metricInverseInBasis_of_orthonormal g e he
  rw [weightedLaplacian_trace, metricTracePair0SAt_eq_sum_basis g e _ hInv,
    inner0S_two_eq_coord g x e _ hInv]
  simp only [identityInvMetric, diagonalInvMetric, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  let H i j := h x (vec2 (I := I) (e i) (e j))
  let R i k l j := metricRm04StandardAt g x (e i) (e k) (e l) (e j)
  calc
    _ = -2 * ∑ i, ∑ k, ∑ l, R i k l i * H k l := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => hh x e he (e i) (e i))
    _ = -2 * ∑ k, ∑ l, (∑ i, R i k l i) * H k l := by
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      rw [show (∑ i, R i k l i) = ricciTensor g x (e k) (e l) from
        sum_orthonormal_curvature_eq_ricci g x e he (e k) (e l)]
      exact congrArg (· * H k l)
        (metricRicciAt_apply_eq_ricciTensor g x (e k) (e l)).symm

end BryantBlueprint
