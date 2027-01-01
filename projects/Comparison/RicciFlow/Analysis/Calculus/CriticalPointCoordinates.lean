/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-! # Critical points under coordinate changes

The Hessian is the actual iterated Fréchet derivative of a scalar function. The
full second-order chain rule contains a term involving the scalar differential
and the second derivative of the coordinate map. That term vanishes at a critical
point. Criticality, strict negativity of the Hessian, and strong Hessian
nondegeneracy are then invariant under an invertible actual coordinate derivative.
No finite-dimensional or completeness assumption is needed. Strong nondegeneracy
means that the actual Hessian, as a continuous linear map to the continuous dual,
is a continuous linear isomorphism; pointwise Banach-space negativity alone is
not asserted to imply this condition.
-/

open Filter Topology
namespace CriticalPoint

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The full scalar Hessian chain rule, including the term that does not vanish
away from critical points. All derivatives are actual Fréchet derivatives. -/
theorem hessian_comp_apply (f : F → ℝ) (φ : E → F) {x : E}
    (hf : ContDiffAt ℝ 2 f (φ x)) (hφ : ContDiffAt ℝ 2 φ x) (v w : E) :
    fderiv ℝ (fderiv ℝ (f ∘ φ)) x v w =
      fderiv ℝ f (φ x) (fderiv ℝ (fderiv ℝ φ) x v w) +
      fderiv ℝ (fderiv ℝ f) (φ x) (fderiv ℝ φ x v) (fderiv ℝ φ x w) := by
  have hφ₁ := hφ.differentiableAt (by norm_num)
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hφ₂ := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : fderiv ℝ (f ∘ φ) =ᶠ[𝓝 x]
      (fun y => (fderiv ℝ f (φ y)).comp (fderiv ℝ φ y)) := by
    filter_upwards [hφ.eventually (by norm_num),
      hφ.continuousAt.eventually (hf.eventually (by norm_num))] with y hφy hfy
    exact fderiv_comp y (hfy.differentiableAt (by norm_num))
      (hφy.differentiableAt (by norm_num))
  have hh := (hf₂.hasFDerivAt.comp x hφ₁.hasFDerivAt).clm_comp hφ₂.hasFDerivAt
  rw [he.fderiv_eq]
  exact congrArg (fun B => B v w) hh.fderiv

/-- At an actual critical point, the scalar Hessian transforms by applying the
actual coordinate derivative to both vector arguments. -/
theorem hessian_comp_apply_of_critical (f : F → ℝ) (φ : E → F) {x : E}
    (hf : ContDiffAt ℝ 2 f (φ x)) (hφ : ContDiffAt ℝ 2 φ x)
    (hcrit : fderiv ℝ f (φ x) = 0) (v w : E) :
    fderiv ℝ (fderiv ℝ (f ∘ φ)) x v w =
      fderiv ℝ (fderiv ℝ f) (φ x) (fderiv ℝ φ x v) (fderiv ℝ φ x w) := by
  rw [hessian_comp_apply f φ hf hφ v w, hcrit]
  simp

/-- Criticality is invariant under a differentiable coordinate map whose actual
derivative is a continuous linear isomorphism. -/
theorem critical_comp_iff (f : F → ℝ) (φ : E → F) {x : E}
    (hf : DifferentiableAt ℝ f (φ x)) (hφ : DifferentiableAt ℝ φ x)
    (hinv : (fderiv ℝ φ x).IsInvertible) :
    fderiv ℝ (f ∘ φ) x = 0 ↔ fderiv ℝ f (φ x) = 0 := by
  obtain ⟨A, hA⟩ := hinv
  rw [fderiv_comp x hf hφ, ← hA]
  constructor
  · intro h
    ext y
    obtain ⟨z, rfl⟩ := A.surjective y
    exact congrArg (fun L => L z) h
  · intro h
    rw [h]
    simp

/-- Strict negativity on nonzero directions is invariant under an invertible
actual coordinate derivative at a critical point. -/
theorem negative_hessian_comp_iff (f : F → ℝ) (φ : E → F) {x : E}
    (hf : ContDiffAt ℝ 2 f (φ x)) (hφ : ContDiffAt ℝ 2 φ x)
    (hcrit : fderiv ℝ f (φ x) = 0) (hinv : (fderiv ℝ φ x).IsInvertible) :
    (∀ v : E, v ≠ 0 → fderiv ℝ (fderiv ℝ (f ∘ φ)) x v v < 0) ↔
      (∀ w : F, w ≠ 0 → fderiv ℝ (fderiv ℝ f) (φ x) w w < 0) := by
  obtain ⟨A, hA⟩ := hinv
  have he (v : E) := hessian_comp_apply_of_critical f φ hf hφ hcrit v v
  simp only [← hA, ContinuousLinearEquiv.coe_coe] at he
  constructor
  · intro h w hw
    obtain ⟨v, rfl⟩ := A.surjective w
    rw [← he]
    exact h v (fun hv => hw (hv ▸ A.map_zero))
  · intro h v hv
    rw [he]
    exact h (A v) (fun hzero => hv (A.map_eq_zero_iff.mp hzero))

/-- Strong Hessian nondegeneracy is invariant under an invertible actual
coordinate derivative at a critical point, including in infinite dimension. -/
theorem isInvertible_hessian_comp_iff (f : F → ℝ) (φ : E → F) {x : E}
    (hf : ContDiffAt ℝ 2 f (φ x)) (hφ : ContDiffAt ℝ 2 φ x)
    (hcrit : fderiv ℝ f (φ x) = 0) (hinv : (fderiv ℝ φ x).IsInvertible) :
    (fderiv ℝ (fderiv ℝ (f ∘ φ)) x).IsInvertible ↔
      (fderiv ℝ (fderiv ℝ f) (φ x)).IsInvertible := by
  obtain ⟨A, hA⟩ := hinv
  let B : (F →L[ℝ] ℝ) ≃L[ℝ] (E →L[ℝ] ℝ) :=
    A.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have he : fderiv ℝ (fderiv ℝ (f ∘ φ)) x =
      B.toContinuousLinearMap.comp
        ((fderiv ℝ (fderiv ℝ f) (φ x)).comp A.toContinuousLinearMap) := by
    ext v w
    rw [hessian_comp_apply_of_critical f φ hf hφ hcrit]
    simp [B, ← hA]
  rw [he]
  simp
end CriticalPoint
