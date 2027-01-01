/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.MinorFrame

/-! # The continuous factor in the pullback volume -/

open scoped Matrix ComplexOrder

namespace Matrix

variable {X : Type*} [TopologicalSpace X] {s : Set X} {d l : ℕ}
  {H : X → Matrix (Fin d ⊕ Fin l) (Fin d ⊕ Fin l) ℂ}
  {g : X → ℂ} {R : X → Matrix (Fin l) (Fin d) ℂ}

/-- Volume induced on the frame after division by the distinguished
minor coefficient. The monomial is absent from this formula. -/
noncomputable def graphVolume (h : Matrix (Fin d ⊕ Fin l) (Fin d ⊕ Fin l) ℂ)
    (A : Matrix (Fin l) (Fin d) ℂ) : ℝ :=
  ((fromRows (1 : Matrix (Fin d) (Fin d) ℂ) A)ᴴ * h * fromRows 1 A).det.re

/-- Matrix operations are continuous through the exceptional divisor.
Only the residual coefficient g occurs in a denominator. -/
theorem continuousOn_graphVolume (ch : ContinuousOn H s)
    (cg : ContinuousOn g s) (cr : ContinuousOn R s) (ng : ∀ x ∈ s, g x ≠ 0) :
    ContinuousOn (fun x => graphVolume (H x) ((g x)⁻¹ • R x)) s := by
  rw [continuousOn_iff_continuous_domRestrict] at ch cg cr ⊢
  have ca : Continuous (fun x : s => (g x)⁻¹ • R x) :=
    (cg.inv₀ (fun x => ng _ x.property)).smul cr
  have cf : Continuous (fun x : s =>
      fromRows (1 : Matrix (Fin d) (Fin d) ℂ) ((g x)⁻¹ • R x)) := by
    refine continuous_matrix fun i j => ?_
    cases i with
    | inl => exact continuous_const
    | inr r => exact (continuous_apply j).comp ((continuous_apply r).comp ca)
  exact Complex.continuous_re.comp
    (((cf.matrix_conjTranspose.matrix_mul ch).matrix_mul cf).matrix_det)

end Matrix
