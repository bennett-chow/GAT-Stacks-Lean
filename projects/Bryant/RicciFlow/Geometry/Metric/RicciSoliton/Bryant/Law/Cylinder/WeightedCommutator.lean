/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.InnerCommutator

/-! # Weighted connection Laplacian and a covariant derivative

These are identities of the geometric differential operators on the given
metric, evaluated in an arbitrary orthonormal basis at one point. They separate
the contracted third-derivative commutators from the derivative of the drift. -/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Pullback DifferentialGeometry.TensorLieDeriv
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.Geometry.Curvature.CovariantDerivative
open DifferentialGeometry.CheegerGromovCompactness BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M]
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) ∞

/-- Smooth tensor field whose value is the weighted rough Laplacian. -/
def weightedRoughField (g : SmoothRiemannianMetric I₄ M) (p : C^∞⟮I₄, M; ℝ⟯) {k : ℕ}
    (A : Field k) : Field k :=
  metricTraceFirstTwoField g (metricNabla0S g (metricNabla0S g A)) -
    partialEval0SField (metricNabla0S g A) (gradG g p)

theorem weightedRoughField_apply (g : SmoothRiemannianMetric I₄ M)
    (p : C^∞⟮I₄, M; ℝ⟯) {k : ℕ} (A : Field k) (x : M) :
    weightedRoughField g p A x = weightedRoughLaplacian0S g p A x := rfl

/-- Differentiating the trace and drift retains the genuine derivative of the drift field. -/
theorem weightedRoughField_deriv (g : SmoothRiemannianMetric I₄ M)
    (p : C^∞⟮I₄, M; ℝ⟯) {k : ℕ} (A : Field k) (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (v : TangentSpace I₄ x) (vs : Fin k → TangentSpace I₄ x) :
    let D := metricNabla0S g A
    let S := metricNabla0S g D
    metricNabla0S g (weightedRoughField g p A) x (Fin.cons v vs) =
      (∑ i, metricNabla0S g S x (Fin.cons v (metricTraceInput (I := I₄) (e i) (e i) vs))) -
      S x (metricTraceInput (I := I₄) v (gradFun g p x) vs) -
      D x (Fin.cons ((LeviCivita g) (gradG g p) x v) vs) := by
  dsimp only
  rw [weightedRoughField, metricNabla0S_sub]
  change (metricNabla0S g (metricTraceFirstTwoField g _) x (Fin.cons v vs)) -
    metricNabla0S g (partialEval0SField _ _) x (Fin.cons v vs) = _
  rw [metricNabla_partialEval, grad_g_apply]
  have ht := nabla_metricTraceFirstTwo0S (LeviCivita g) g (LeviCivita_isMetricCompatible g)
    (metricNabla0S g (metricNabla0S g A)) e _ (metricInverseInBasis_of_orthonormal g e he) v vs
  simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at ht
  rw [← sub_add_eq_sub_sub, sub_left_inj]
  exact ht

/-- Geometric third-derivative commutator, prior to applying the two Ricci identities. -/
theorem weighted_commutator_frame (g : SmoothRiemannianMetric I₄ M)
    (p : C^∞⟮I₄, M; ℝ⟯) {k : ℕ} (A : Field k) (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (v : TangentSpace I₄ x) (vs : Fin k → TangentSpace I₄ x) :
    let D := metricNabla0S g A
    let S := metricNabla0S g D
    let T := metricNabla0S g S x
    weightedRoughLaplacian0S g p D x (Fin.cons v vs) -
      metricNabla0S g (weightedRoughField g p A) x (Fin.cons v vs) =
      (∑ i, (T (metricTraceInput (I := I₄) (e i) (e i) (Fin.cons v vs)) -
        T (Fin.cons v (metricTraceInput (I := I₄) (e i) (e i) vs)))) +
      (S x (metricTraceInput (I := I₄) v (gradFun g p x) vs) -
        S x (Fin.cons (gradFun g p x) (Fin.cons v vs))) +
      D x (Fin.cons ((LeviCivita g) (gradG g p) x v) vs) := by
  dsimp only
  rw [weightedRoughLaplacian0S_frame g p _ x e he, weightedRoughField_deriv g p A x e he,
    Finset.sum_sub_distrib]
  ring

end BryantLaw
