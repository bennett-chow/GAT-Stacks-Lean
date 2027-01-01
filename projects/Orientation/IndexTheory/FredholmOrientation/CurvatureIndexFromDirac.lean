import IndexTheory.Index.FredholmRestrictedParameter
import IndexTheory.Index.FredholmRealification
import IndexTheory.Index.CurvatureProjectionFredholm
import IndexTheory.FredholmOrientation.CoulombInverseCompleteness
import Mathlib.Tactic.Linter

/-! Derive the curvature Fredholm/index input from the original complex
Dirac operator. The parameter-projection adapter retains the proof of the
private ordinary helper in UniversalFirstParameter4, with minimal imports.
Its kernel swap preserves the actual coordinates and original cokernel index.
No literal SW or unique-continuation producer is imported. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.FredholmOrientation.CurvatureIndexFromDirac

open Set Topology IndexTheory.Index LevelSetFredholmCriticalValues

section Real

variable {P E F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def projection (U : P × E →L[ℝ] F) : U.ker →L[ℝ] P :=
  (ContinuousLinearMap.fst ℝ P E).domRestrict U.ker

private theorem block_formula (D : E →L[ℝ] F) (U : P × E →L[ℝ] F)
    (h : ∀ e, U (0, e) = D e) (p : P) (e : E) :
    U (p, e) = D e + (U.comp (ContinuousLinearMap.inl ℝ P E)) p := by
  have he : (p, e) = (p, 0) + (0, e) := by simp
  rw [he, map_add, h, add_comm]
  rfl

def kernelSwap (D : E →L[ℝ] F) (U : P × E →L[ℝ] F)
    (h : ∀ e, U (0, e) = D e) :
    U.ker ≃L[ℝ] (RestrictedParameter.augmentedMap D
      (U.comp (ContinuousLinearMap.inl ℝ P E))).ker := by
  let A := RestrictedParameter.augmentedMap D (U.comp (ContinuousLinearMap.inl ℝ P E))
  let S := ContinuousLinearEquiv.prodComm ℝ P E
  let T : U.ker →L[ℝ] A.ker :=
    (S.toContinuousLinearMap.comp U.ker.subtypeL).codRestrict A.ker (by
      intro x
      change D x.val.2 + (U.comp (ContinuousLinearMap.inl ℝ P E)) x.val.1 = 0
      exact (block_formula D U h x.val.1 x.val.2).symm.trans x.property)
  let R : A.ker →L[ℝ] U.ker :=
    (S.symm.toContinuousLinearMap.comp A.ker.subtypeL).codRestrict U.ker (by
      intro x
      change U (x.val.2, x.val.1) = 0
      exact (block_formula D U h x.val.2 x.val.1).trans x.property)
  exact ContinuousLinearEquiv.equivOfInverse T R
    (fun x => Subtype.ext rfl) (fun x => Subtype.ext rfl)

theorem kernelSwap_coe (D : E →L[ℝ] F) (U : P × E →L[ℝ] F)
    (h : ∀ e, U (0, e) = D e) (x : U.ker) :
    (kernelSwap D U h x).val = (x.val.2, x.val.1) := rfl

theorem projection_fredholm_index [CompleteSpace E] [CompleteSpace P]
    (D : E →L[ℝ] F) (U : P × E →L[ℝ] F)
    (h : ∀ e, U (0, e) = D e) (hD : D.IsFredholm) (hU : Function.Surjective U) :
    (projection U).IsFredholm ∧ (projection U).toLinearMap.index = D.toLinearMap.index := by
  let B := U.comp (ContinuousLinearMap.inl ℝ P E)
  have hs : Function.Surjective (RestrictedParameter.augmentedMap D B) := by
    intro y
    obtain ⟨x, hx⟩ := hU y
    exact ⟨(x.2, x.1), (block_formula D U h x.1 x.2).symm.trans hx⟩
  let S := kernelSwap D U h
  have he : projection U = (RestrictedParameter.parameterProjection D B).comp S.toContinuousLinearMap := by
    ext x
    rfl
  have hp := RestrictedParameter.isFredholm_parameterProjection D B hD hs
  refine ⟨he ▸ (ContinuousLinearMap.isFredholm_comp_equiv.mpr hp), ?_⟩
  have hS : S.toContinuousLinearMap.toLinearMap.index = 0 :=
    LinearMap.index_of_bijective S.bijective
  rw [he, hp.index_comp S.isFredholm, hS, add_zero]
  exact RestrictedParameter.parameterProjection_index D B hs

end Real

section Complex

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The first parameter derivative has twice the SAME complex Dirac index. -/
theorem restricted_first
    (G : P × E → F) (x : P × E) (D : E →L[ℂ] F) (hD : D.IsFredholm)
    (hslice : (fderiv ℝ G x).comp (ContinuousLinearMap.inr ℝ P E) = D.restrictScalars ℝ)
    (hs : Function.Surjective (fderiv ℝ G x)) :
    (restrictedDerivative G Prod.fst x).IsFredholm ∧
      (restrictedDerivative G Prod.fst x).toLinearMap.index = 2 * D.toLinearMap.index := by
  have hi := projection_fredholm_index (D.restrictScalars ℝ) (fderiv ℝ G x)
    (fun v => congrArg (fun A : E →L[ℝ] F => A v) hslice) (isFredholm_realification D hD) hs
  have he : restrictedDerivative G Prod.fst x = projection (fderiv ℝ G x) := by
    unfold restrictedDerivative projection
    rw [show fderiv ℝ (Prod.fst : P × E → P) x = ContinuousLinearMap.fst ℝ P E from
      (ContinuousLinearMap.fst ℝ P E).fderiv]
    rfl
  rw [he]
  exact ⟨hi.1, hi.2.trans (index_realification D)⟩

/-- Both curvature indices follow from the given Dirac/splitting data.
Completeness of Z is derived from the original two-sided Coulomb inverse. -/
theorem curvature_pair
    (G : P × E → F) (f₁ f₂ : P × E → Z) (L : P →L[ℝ] Z)
    (T3 : Z →L[ℝ] P)
    (hr : L.comp T3 = ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L = ContinuousLinearMap.id ℝ P)
    (x : P × E) (D : E →L[ℂ] F) (hD : D.IsFredholm)
    (hslice : (fderiv ℝ G x).comp (ContinuousLinearMap.inr ℝ P E) = D.restrictScalars ℝ)
    (hs : Function.Surjective (fderiv ℝ G x))
    (hsecond : HasFDerivAt f₂ (-L.comp (ContinuousLinearMap.fst ℝ P E)) x)
    (hc : IsCompactOperator (fderiv ℝ f₁ x - fderiv ℝ f₂ x)) :
    (restrictedDerivative G f₁ x).IsFredholm ∧
      (restrictedDerivative G f₂ x).IsFredholm ∧
      (restrictedDerivative G f₁ x).toLinearMap.index = 2 * D.toLinearMap.index ∧
      (restrictedDerivative G f₂ x).toLinearMap.index = 2 * D.toLinearMap.index := by
  let : CompleteSpace Z := CoulombInverseCompleteness.complete_target L T3 hr hl
  obtain ⟨hf, hi⟩ := restricted_first G x D hD hslice hs
  obtain ⟨h₁, h₂, hi₁, hi₂, _⟩ := CurvatureProjectionFredholm.two_curvature_derivatives
    G f₁ f₂ L T3 hr hl x hf hsecond hc
  exact ⟨h₁, h₂, hi₁.trans hi, hi₂.trans hi⟩

end Complex

end IndexTheory.FredholmOrientation.CurvatureIndexFromDirac

#lint- only unusedArguments simpNF checkType synTaut
