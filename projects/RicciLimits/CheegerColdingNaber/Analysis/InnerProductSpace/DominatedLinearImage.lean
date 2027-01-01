/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Isomorphisms

/-! Hilbert representation for a functional dominated by the norm of a linear image. -/
noncomputable section
open Set
open scoped RealInnerProductSpace
namespace InnerProductSpace

/-- A scalar linear functional dominated by the norm of a Hilbert-space image
has a representing vector with the same bound, without injectivity or density
assumptions on the image map. -/
theorem exists_inner_representative_of_linear_image_bound
    {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (u : V →ₗ[ℝ] H) (f : V →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x, |f x| ≤ C * ‖u x‖) :
    ∃ w : H, ‖w‖ ≤ C ∧ ∀ x, inner ℝ w (u x) = f x := by
  have hk : u.ker ≤ f.ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply abs_eq_zero.mp
    apply le_antisymm _ (abs_nonneg _)
    simpa only [LinearMap.mem_ker.mp hx, norm_zero, mul_zero] using hbound x
  let f₀ : u.range →ₗ[ℝ] ℝ :=
    (u.ker.liftQ f hk).comp u.quotKerEquivRange.symm.toLinearMap
  have heq (x : V) : f₀ ⟨u x, u.mem_range_self x⟩ = f x := by
    simp only [f₀, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image, Submodule.liftQ_apply, Submodule.mkQ_apply]
  have hnorm (y : u.range) : ‖f₀ y‖ ≤ C * ‖y‖ := by
    obtain ⟨x, hx⟩ := y.property
    have hy : y = ⟨u x, u.mem_range_self x⟩ := Subtype.ext hx.symm
    rw [hy, heq, Real.norm_eq_abs]
    exact hbound x
  let F₀ : u.range →L[ℝ] ℝ := f₀.mkContinuous C hnorm
  obtain ⟨F, hF, hFnorm⟩ := exists_extension_norm_eq u.range F₀
  let w : H := (toDual ℝ H).symm F
  refine ⟨w, ?_, ?_⟩
  · calc
      ‖w‖ = ‖F‖ := (toDual ℝ H).symm.norm_map F
      _ = ‖F₀‖ := hFnorm
      _ ≤ C := F₀.opNorm_le_bound hC hnorm
  · intro x
    rw [show inner ℝ w (u x) = F (u x) from toDual_symm_apply]
    exact (hF ⟨u x, u.mem_range_self x⟩).trans (heq x)
end InnerProductSpace
