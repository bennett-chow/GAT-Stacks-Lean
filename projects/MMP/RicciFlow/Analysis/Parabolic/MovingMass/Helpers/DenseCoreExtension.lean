/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Operator.Extend

/-! Unelaborated SOURCE candidates; no kernel-check claim. -/

noncomputable section
open Filter Set
namespace Pro.MovingMass
variable {C W : Type*} [AddCommGroup C] [Module ℝ C]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
/-- Reuse the actual native dense-extension construction. The geometric supplier must
produce the core map and both estimates before this helper can be instantiated. -/
def extendCoreEquiv (B : C ≃ₗ[ℝ] C) (e : C →ₗ[ℝ] W) (he : DenseRange e)
    (hB : ∃ K : ℝ, ∀ v, ‖e (B v)‖ ≤ K * ‖e v‖)
    (hBi : ∃ K : ℝ, ∀ v, ‖e (B.symm v)‖ ≤ K * ‖e v‖) : W ≃L[ℝ] W :=
  B.extend e e he hB he hBi
/-- The extended map is the actual core multiplier. -/
theorem extendCoreEquiv_core (B : C ≃ₗ[ℝ] C) (e : C →ₗ[ℝ] W) (he : DenseRange e)
    (hB : ∃ K : ℝ, ∀ v, ‖e (B v)‖ ≤ K * ‖e v‖)
    (hBi : ∃ K : ℝ, ∀ v, ‖e (B.symm v)‖ ≤ K * ‖e v‖) (v : C) :
    extendCoreEquiv B e he hB hBi (e v) = e (B v) :=
  B.extend_eq e e he hB he hBi v
/-- The inverse is also the extended physical inverse, not an auxiliary bijection. -/
theorem extendCoreEquiv_inverse_core (B : C ≃ₗ[ℝ] C) (e : C →ₗ[ℝ] W) (he : DenseRange e)
    (hB : ∃ K : ℝ, ∀ v, ‖e (B v)‖ ≤ K * ‖e v‖)
    (hBi : ∃ K : ℝ, ∀ v, ‖e (B.symm v)‖ ≤ K * ‖e v‖) (v : C) :
    (extendCoreEquiv B e he hB hBi).symm (e v) = e (B.symm v) :=
  B.extend_symm_eq e e he hB he hBi v
/-- Native extension transmits the derived bound to every element of W. -/
theorem extendCoreEquiv_bound (B : C ≃ₗ[ℝ] C) (e : C →ₗ[ℝ] W) (he : DenseRange e)
    (K : ℝ) (hB : ∀ v, ‖e (B v)‖ ≤ K * ‖e v‖)
    (hBi : ∃ K : ℝ, ∀ v, ‖e (B.symm v)‖ ≤ K * ‖e v‖) (f : W) :
    ‖extendCoreEquiv B e he ⟨K,hB⟩ hBi f‖ ≤ K * ‖f‖ :=
  B.norm_extend_le e e K he hB he hBi f
end Pro.MovingMass
