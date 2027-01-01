import IndexTheory.Analysis.MultilinearComponentBounds
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Derivative bounds from actual scalar coefficient derivatives -/
set_option autoImplicit false
noncomputable section
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluation of a bilinear coefficient commutes with its actual derivative
at every order allowed by the local differentiability hypothesis. -/
theorem iteratedFDeriv_bilinear_apply_const
    {f : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E} {k : ℕ}
    (hf : ContDiffAt ℝ k f x) (v w : E) (s : Fin k → E) :
    iteratedFDeriv ℝ k (fun y => f y v w) x s =
      iteratedFDeriv ℝ k f x s v w := by
  let L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ w).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)
  exact congrArg (fun T => T s) (L.iteratedFDeriv_comp_left hf le_rfl)

/-- Scalar component derivative bounds in a fixed basis imply an operator-norm
derivative bound. The constant depends only on the basis and derivative order,
not on the coefficient field, evaluation point or bound. -/
theorem exists_norm_iteratedFDeriv_le_of_scalar_components
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E),
      ContDiffAt ℝ k f x → ∀ δ : ℝ, 0 ≤ δ →
      (∀ s : Fin k → ι, ∀ i j : ι,
        |iteratedFDeriv ℝ k (fun y => f y (b i) (b j)) x (fun d => b (s d))| ≤ δ) →
      ‖iteratedFDeriv ℝ k f x‖ ≤ C * δ := by
  obtain ⟨C,hC,hbound⟩ := exists_norm_le_of_multilinear_bilinear_components b k
  refine ⟨C,hC,fun f x hf δ hδ hcomp => hbound _ δ hδ ?_⟩
  intro s i j
  rw [← iteratedFDeriv_bilinear_apply_const hf]
  exact hcomp s i j

end IndexTheory
