/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.InnerProductSpace.ExteriorAction
import CheegerColdingNaber.Geometry.Metric.GradientExterior
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.Ricci

/-! The actual cotangent Ricci action on the original differentials. -/
noncomputable section
namespace DifferentialGeometry
open Bundle Manifold Geometry.Operator Geometry.Curvature
open scoped Manifold ContDiff BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual Ricci covectors in the original cotangent wedge satisfy the induced lower bound. -/
theorem inner_exterior_ricci_mfderiv_normalized_ge
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ) (x : M) {κ : ℝ}
    (hRic : ∀ v : TangentSpace I x, -κ * g.inner x v v ≤ ricciTensor g x v v) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    let du : Fin k → TangentSpace I x →L[ℝ] ℝ := fun i => mfderiv I 𝓘(ℝ, ℝ) (u i) x
    (-(k : ℝ) * κ * ‖exteriorPower.ιMulti ℝ k du‖ ≤
      inner ℝ (∑ j, exteriorPower.ιMulti ℝ k
        (Function.update du j (ricciTensor g x (gradFun g (u j) x))))
        (‖exteriorPower.ιMulti ℝ k du‖⁻¹ • exteriorPower.ιMulti ℝ k du)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : NormedSpace ℝ (TangentSpace I x) := inferInstance
  let : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
  let e := InnerProductSpace.toDual ℝ (TangentSpace I x)
  let P : (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
    e.toLinearEquiv.toLinearMap.comp
      ((ricciSharp g x).toLinearMap.comp e.symm.toLinearEquiv.toLinearMap)
  have hi (α β : TangentSpace I x →L[ℝ] ℝ) :
      inner ℝ (P α) β = ricciTensor g x (e.symm α) (e.symm β) := by
    change inner ℝ (e.symm (e (ricciSharp g x (e.symm α)))) (e.symm β) = _
    rw [e.symm_apply_apply]
    exact inner_ricciSharp g x _ _
  have hPs : P.IsSymmetric := by
    intro α β
    calc
      _ = ricciTensor g x (e.symm α) (e.symm β) := hi α β
      _ = ricciTensor g x (e.symm β) (e.symm α) := ricciTensor_symm g x _ _
      _ = inner ℝ (P β) α := (hi β α).symm
      _ = _ := real_inner_comm _ _
  have hP : ∀ α, -κ * ‖α‖ ^ 2 ≤ inner ℝ (P α) α := by
    intro α
    rw [hi]
    have hh := hRic (e.symm α)
    change -κ * inner ℝ (e.symm α) (e.symm α) ≤ _ at hh
    simpa only [real_inner_self_eq_norm_sq, e.symm.norm_map] using hh
  have hd (j : Fin k) : e (gradFun g (u j) x) = mfderiv I 𝓘(ℝ, ℝ) (u j) x := by
    ext w
    exact inner_gradFun g (u j) x w
  have hp (j : Fin k) : P (mfderiv I 𝓘(ℝ, ℝ) (u j) x) =
      ricciTensor g x (gradFun g (u j) x) := by
    rw [← hd j]
    ext w
    change g.inner x (ricciSharp g x (e.symm (e (gradFun g (u j) x)))) w = _
    rw [e.symm_apply_apply, inner_ricciSharp]
  have hh := exteriorPower.inner_sum_ιMulti_update_normalized_ge
    (fun j => mfderiv I 𝓘(ℝ, ℝ) (u j) x) P hPs hP
  simpa only [hp] using hh
end DifferentialGeometry
