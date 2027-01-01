/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Connection.ExteriorDerivative
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientDerivativeEnergy

/-! Actual exterior derivative energy of metric gradients. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry
open Geometry.Connection Geometry.Operator Geometry.Curvature Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual exterior gradient energy is bounded by the original metric Hessian energies. -/
theorem sum_norm_exterior_gradient_derivative_sq_le
    (g : SmoothRiemannianMetric I M) {k n : ℕ} (u : Fin k → M → ℝ)
    (hu : ∀ a, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u a)) (x : M)
    (B : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0)
    {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ a, Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ L) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    letI targetNorm : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := fun y =>
      instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
    letI : ∀ y : M, SeminormedAddCommGroup (TangentSpace I y) := fun y =>
      (targetNorm y).toSeminormedAddCommGroup
    letI targetInner : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := fun y =>
      Bundle.instInnerProductSpaceReal y
    letI : ∀ y : M, FiniteDimensional ℝ (TangentSpace I y) := fun _ => inferInstance
    letI := Bundle.ExteriorPower.totalSpaceTopology E (TangentSpace I : M → Type _) k
    letI := Bundle.ExteriorPower.fiberBundle E (TangentSpace I : M → Type _) k
    letI := Bundle.ExteriorPower.vector_bundle E (TangentSpace I : M → Type _) k
    (∑ j, ‖(@CovariantDerivative.exteriorPower E _ _ _ H _ I M _ _ _ _ E _ _ _
        (TangentSpace I : M → Type _) _ targetNorm targetInner
        TangentSpace.fiberBundle _ _ (LeviCivita g) k)
      (fun y => exteriorPower.ιMulti ℝ k (fun a => gradFun g (u a) y)) x (B j)‖ ^ 2) ≤
      L ^ (2 * (k - 1)) * (k : ℝ) * ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let targetNorm : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := fun y =>
    instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
  let : ∀ y : M, SeminormedAddCommGroup (TangentSpace I y) := fun y =>
    (targetNorm y).toSeminormedAddCommGroup
  let targetInner : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := fun y =>
      Bundle.instInnerProductSpaceReal y
  let : ∀ y : M, FiniteDimensional ℝ (TangentSpace I y) := fun _ => inferInstance
  let := Bundle.ExteriorPower.totalSpaceTopology E (TangentSpace I : M → Type _) k
  let := Bundle.ExteriorPower.fiberBundle E (TangentSpace I : M → Type _) k
  let := Bundle.ExteriorPower.vector_bundle E (TangentSpace I : M → Type _) k
  have hY (a : Fin k) := (gradFun_contMDiff_total g (hu a)).mdifferentiableAt (by simp) (x := x)
  have hbound (a : Fin k) : ‖gradFun g (u a) x‖ ≤ L := hL a
  have henergy (a : Fin k) :
      (∑ j, ‖LeviCivita g (gradFun g (u a)) x (B j)‖ ^ 2) =
        normSq0S g x 2 (hessTensorAt g (u a) x) := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact sum_inner_cov_gradient_eq_normSq_hessian g (hu a) x B hB
  calc
    _ ≤ ∑ j, L ^ (2 * (k - 1)) * (k : ℝ) *
        ∑ a, ‖LeviCivita g (gradFun g (u a)) x (B j)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      exact @CovariantDerivative.norm_exteriorPower_ιMulti_sq_le E _ _ _ H _ I M _ _ _ _
        E _ _ _ (TangentSpace I : M → Type _) _ targetNorm targetInner
        TangentSpace.fiberBundle TangentSpace.vectorBundle inferInstance
        (LeviCivita g) k (fun a => gradFun g (u a)) x hY (B j) L hL0 hbound
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [henergy]
end DifferentialGeometry
