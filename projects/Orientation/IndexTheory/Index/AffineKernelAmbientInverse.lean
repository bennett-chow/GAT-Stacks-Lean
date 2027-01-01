import IndexTheory.Index.CurvatureWholeStableReference
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.AffineKernelAmbientInverse
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The original ambient inverse is a single bounded linear map, independent
of all local frames and right-inverse choices. The real W factor is retained. -/
def reconstruct (T3 : Z →L[ℝ] P) (W : Submodule ℝ Z) :
    E × W →L[ℝ] (P × E) × W :=
  (((T3.comp W.subtypeL).comp (ContinuousLinearMap.snd ℝ E W)).prod
    (ContinuousLinearMap.fst ℝ E W)).prod (ContinuousLinearMap.snd ℝ E W)

theorem reconstruct_apply (T3 : Z →L[ℝ] P) (W : Submodule ℝ Z) (v : E × W) :
    reconstruct T3 W v = ((T3 (v.2 : Z),v.1),v.2) := rfl

/-- Any actual affine fiber comparison with the established forward formula
has this exact inverse on the original ambient carrier. -/
theorem inverse_formula
    (G : P × E → F) (f₂ : P × E → Z) (x : P × E) (D : E →L[ℂ] F)
    (L : P →L[ℝ] Z)
    (hsecond : HasFDerivAt f₂ (-L.comp (ContinuousLinearMap.fst ℝ P E)) x)
    (T3 : Z →L[ℝ] P) (hl : T3.comp L = ContinuousLinearMap.id ℝ P)
    (W : Submodule ℝ Z)
    (e : (ActualAffineKernelFamily.joined (fderiv ℝ G x) (fderiv ℝ f₂ x) W).ker ≃L[ℝ]
      ((D.restrictScalars ℝ).coprod (CurvatureCoefficient.coupling G T3 W x)).ker)
    (he : ∀ k, (e k).val = (k.val.1.2,k.val.2))
    (v : ((D.restrictScalars ℝ).coprod (CurvatureCoefficient.coupling G T3 W x)).ker) :
    (e.symm v).val = reconstruct T3 W v.val := by
  have hf := congrArg Prod.snd (e.symm v).property
  change (fderiv ℝ f₂ x) (e.symm v).val.1 + ((e.symm v).val.2 : Z) = 0 at hf
  have hder : (fderiv ℝ f₂ x) (e.symm v).val.1 = -L (e.symm v).val.1.1 :=
    congrArg (fun Q : P × E →L[ℝ] Z => Q (e.symm v).val.1) hsecond.fderiv
  rw [hder] at hf
  have hL : L (e.symm v).val.1.1 = ((e.symm v).val.2 : Z) :=
    neg_injective (eq_neg_of_add_eq_zero_left hf)
  have hi := congrArg (fun A : P →L[ℝ] P => A (e.symm v).val.1.1) hl
  have hp : (e.symm v).val.1.1 = T3 ((e.symm v).val.2 : Z) :=
    hi.symm.trans (congrArg T3 hL)
  have hv := he (e.symm v)
  rw [ContinuousLinearEquiv.apply_symm_apply] at hv
  have hv₁ := (congrArg Prod.fst hv).symm
  have hv₂ := (congrArg Prod.snd hv).symm
  change (e.symm v).val = ((T3 (v.val.2 : Z),v.val.1),v.val.2)
  apply Prod.ext
  · apply Prod.ext
    · rw [hp,hv₂]
    · exact hv₁
  · exact hv₂

/-- The existing genuine affine fiber producer now exports BOTH actual
ambient formulas. No continuity of arbitrary pointwise choices is assumed. -/
theorem exists_fiber
    (G : P × E → F) (f₂ : P × E → Z) (x : P × E) (D : E →L[ℂ] F)
    (hG : ContDiff ℝ ∞ G)
    (hreal : (fderiv ℝ G x).comp (ContinuousLinearMap.inr ℝ P E) = D.restrictScalars ℝ)
    (S : F →L[ℝ] P × E) (hS : (fderiv ℝ G x).comp S = ContinuousLinearMap.id ℝ F)
    (L : P →L[ℝ] Z)
    (hsecond : HasFDerivAt f₂ (-L.comp (ContinuousLinearMap.fst ℝ P E)) x)
    (T3 : Z →L[ℝ] P) (hr : L.comp T3 = ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L = ContinuousLinearMap.id ℝ P) (W : Submodule ℝ Z) :
    ∃ e : (ActualAffineKernelFamily.joined (fderiv ℝ G x) (fderiv ℝ f₂ x) W).ker ≃L[ℝ]
      ((D.restrictScalars ℝ).coprod (CurvatureCoefficient.coupling G T3 W x)).ker,
      (∀ k, (e k).val = (k.val.1.2,k.val.2)) ∧
      (∀ v, (e.symm v).val = reconstruct T3 W v.val) := by
  obtain ⟨e,he⟩ := CurvatureWholeStableReference.affine_fiber
    G f₂ x D hG hreal S hS L hsecond T3 hr hl W
  exact ⟨e,he,inverse_formula G f₂ x D L hsecond T3 hl W e he⟩

end IndexTheory.Index.AffineKernelAmbientInverse
#lint- only unusedArguments simpNF checkType synTaut
