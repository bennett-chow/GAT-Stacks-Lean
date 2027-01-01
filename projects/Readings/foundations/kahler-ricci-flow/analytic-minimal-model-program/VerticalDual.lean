/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! # The dual of the projection onto a complex line

The frame sends a vector in a Hermitian model space to its spatial
and vertical components. No continuity is required of the chosen
frame. Continuous local frames for the same vertical differential
suffice for continuity of its squared norm.
-/

open Filter InnerProductSpace
open scoped Topology InnerProductSpace

namespace ContinuousLinearEquiv

variable {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Riesz representative of the last coordinate in a product frame. -/
noncomputable def verticalDual (A : H ≃L[ℂ] W × ℂ) : H :=
  (toDual ℂ H).symm ((ContinuousLinearMap.snd ℂ W ℂ).comp A.toContinuousLinearMap)

/-- Pairing with the dual reads the vertical component, with its phase. -/
theorem inner_verticalDual (A : H ≃L[ℂ] W × ℂ) (e : H) :
    ⟪A.verticalDual, e⟫_ℂ = (A e).2 := by
  rw [verticalDual, toDual_symm_apply]
  rfl

/-- The lift of the unit vertical vector pairs to one. -/
theorem verticalDual_ne_zero (A : H ≃L[ℂ] W × ℂ) : A.verticalDual ≠ 0 := by
  intro h
  have eq := A.inner_verticalDual (A.symm (0, 1))
  rw [h, inner_zero_left, apply_symm_apply] at eq
  exact zero_ne_one eq

/-- The vertical dual transforms by the inverse unitary change of frame.
The two spatial coordinate systems need not agree. -/
theorem verticalDual_change {A B : H ≃L[ℂ] W × ℂ} (U : H ≃ₗᵢ[ℂ] H)
    (same : ∀ e, (A e).2 = (B (U e)).2) :
    U A.verticalDual = B.verticalDual := by
  apply ext_inner_right ℂ
  intro v
  obtain ⟨e, rfl⟩ := U.surjective v
  rw [U.inner_map_map, inner_verticalDual, inner_verticalDual, same]

/-- Local continuous representatives of the vertical coordinate
determine a continuous squared norm through arbitrary frame changes. -/
theorem continuous_verticalDual_norm_sq {X : Type*} [TopologicalSpace X]
    {A : X → H ≃L[ℂ] W × ℂ}
    (charts : ∀ x, ∃ B : X → H ≃L[ℂ] W × ℂ,
      ContinuousAt (fun y => (B y).toContinuousLinearMap) x ∧
      ∀ᶠ y in 𝓝 x, ∃ U : H ≃ₗᵢ[ℂ] H, ∀ e, (A y e).2 = (B y (U e)).2) :
    Continuous (fun x => ‖(A x).verticalDual‖ ^ 2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨B, cb, same⟩ := charts x
  have cm : ContinuousAt (fun y =>
      (ContinuousLinearMap.snd ℂ W ℂ).comp (B y).toContinuousLinearMap) x :=
    continuousAt_const.clm_comp cb
  apply (show ContinuousAt (fun y => ‖(B y).verticalDual‖ ^ 2) x from
    (((toDual ℂ H).symm.continuous.continuousAt.comp cm).norm.pow 2)).congr
  filter_upwards [same] with y hy
  obtain ⟨U, hu⟩ := hy
  rw [← verticalDual_change U hu, U.norm_map]

/-- The reference form is the sum of a nonnegative spatial form and
the flat form with coefficient M. The vertical component costs 1/M. -/
theorem verticalDual_reference (A : H ≃L[ℂ] W × ℂ) {T : W → ℝ} (ht : ∀ x, 0 ≤ T x)
    {M : ℝ} (hm : 0 < M) (e : H) :
    ‖⟪A.verticalDual, e⟫_ℂ‖ ^ 2 ≤ M⁻¹ * (T (A e).1 + M * ‖(A e).2‖ ^ 2) := by
  rw [inner_verticalDual, le_inv_mul_iff₀ hm]
  exact le_add_of_nonneg_left (ht _)

end ContinuousLinearEquiv
