/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckCorrection.ProductJets

/-! Orthogonal normalization preserves the second derivative norm of a lifted transition. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace DifferentialGeometry.FourManifold
local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "Id" => ContinuousLinearMap.id ℝ E

/-- Orthogonal postcomposition and subtraction of the identity leave the Hessian norm
unchanged. The value and first derivative become exactly the errors from the same rotation. -/
theorem normalized_displacement_jets (A : E ≃ₗᵢ[ℝ] E) {F : E → E} {U : Set E} (ho : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) {x : E} (hx : x ∈ U) :
    let f := fun y => A.symm (F y) - y
    ‖f x‖ = ‖F x - A x‖ ∧
    ‖fderiv ℝ f x‖ = ‖fderiv ℝ F x - A.toContinuousLinearEquiv.toContinuousLinearMap‖ ∧
    ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖fderiv ℝ (fderiv ℝ F) x‖ := by
  let T := A.symm.toLinearIsometry ∘ F
  let f (y : E) := T y-y
  let B := A.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let B' := A.toContinuousLinearEquiv.toContinuousLinearMap
  have hs (y : E) (hy : y ∈ U) : ContDiffAt ℝ ∞ F y := hF.contDiffAt (ho.mem_nhds hy)
  have ht (y : E) (hy : y ∈ U) : DifferentiableAt ℝ T y :=
    B.differentiableAt.comp y ((hs y hy).differentiableAt (by simp))
  have df (y : E) (hy : y ∈ U) : fderiv ℝ f y = fderiv ℝ T y - Id :=
    ((ht y hy).hasFDerivAt.sub (hasFDerivAt_id y)).fderiv
  have hL : fderiv ℝ T x = B.comp (fderiv ℝ F x) :=
    (B.hasFDerivAt.comp x ((hs x hx).differentiableAt (by simp)).hasFDerivAt).fderiv
  have hid : B.comp B' = Id := ContinuousLinearMap.ext fun y => A.symm_apply_apply y
  change ‖f x‖ = _ ∧ ‖fderiv ℝ f x‖ = _ ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ = _
  refine ⟨?_,?_,?_⟩
  · change ‖A.symm (F x) - x‖ = _
    rw [← A.norm_map (A.symm (F x)-x),map_sub,A.apply_symm_apply]
  · rw [df x hx,hL,← hid,← ContinuousLinearMap.comp_sub]
    exact A.symm.toLinearIsometry.norm_toContinuousLinearMap_comp
  · have hnear : fderiv ℝ f =ᶠ[𝓝 x] fun y => fderiv ℝ T y - Id := by
      filter_upwards [ho.mem_nhds hx] with y hy
      exact df y hy
    rw [hnear.fderiv_eq,fderiv_sub_const]
    have h := A.symm.toLinearIsometry.norm_iteratedFDeriv_comp_left (hs x hx)
      (i := 2) (by simp)
    have h₂ (g : E → E) : ‖iteratedFDeriv ℝ 2 g x‖ = ‖fderiv ℝ (fderiv ℝ g) x‖ := by
      rw [← norm_iteratedFDeriv_one]
      exact (norm_iteratedFDeriv_fderiv (n := 1)).symm
    exact ((h₂ T).symm.trans h).trans (h₂ F)

end DifferentialGeometry.FourManifold
