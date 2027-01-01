import IndexTheory.Index.CurvatureGlobalOrientation
import Mathlib.Tactic.Linter

/-! Localize the genuine affine reference construction to the retained base.
No splitting of dG outside that base is used. All inverse and kernel maps
come from the existing finite-cokernel and affine-reconstruction lemmas. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.FredholmOrientation.LocalCurvatureReference

open Set Topology IndexTheory.Index
open scoped ContDiff

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem continuous_slice
    (G : P × E → F) (D : P × E → E →L[ℂ] F) (hG : ContDiff ℝ ∞ G)
    (K : Set (P × E))
    (hslice : ∀ x ∈ K, (fderiv ℝ G x).comp (ContinuousLinearMap.inr ℝ P E) =
      (D x).restrictScalars ℝ) : Continuous (fun x : K => D x.val) := by
  apply (ContinuousLinearMap.restrictScalarsIsometry ℂ E F ℝ ℝ).isEmbedding.continuous_iff.mpr
  have he : (fun x : K => (D x.val).restrictScalars ℝ) =
      fun x => (fderiv ℝ G x.val).comp (ContinuousLinearMap.inr ℝ P E) := by
    funext x
    exact (hslice x.val x.property).symm
  change Continuous (fun x : K => (D x.val).restrictScalars ℝ)
  rw [he]
  exact ((hG.continuous_fderiv (by simp)).comp continuous_subtype_val).clm_comp continuous_const

/-- A common reference on K only needs the pointwise analytic data on K. -/
theorem of_on_set [CompleteSpace E]
    (G : P × E → F) (D : P × E → E →L[ℂ] F) (f₂ : P × E → Z)
    (L : P →L[ℝ] Z) (hG : ContDiff ℝ ∞ G) (K : Set (P × E))
    (hslice : ∀ x ∈ K, (fderiv ℝ G x).comp (ContinuousLinearMap.inr ℝ P E) =
      (D x).restrictScalars ℝ)
    (hsplit : ∀ x ∈ K, ∃ S : F →L[ℝ] P × E,
      (fderiv ℝ G x).comp S = ContinuousLinearMap.id ℝ F)
    (hD : ∀ x ∈ K, (D x).IsFredholm)
    (hsecond : ∀ x ∈ K, HasFDerivAt f₂ (-L.comp (ContinuousLinearMap.fst ℝ P E)) x)
    (ind : ℤ) (hi : ∀ x ∈ K, (D x).toLinearMap.index = ind)
    (T3 : Z →L[ℝ] P)
    (hr : L.comp T3 = ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L = ContinuousLinearMap.id ℝ P)
    (W : Submodule ℝ Z) [FiniteDimensional ℝ W] (x₀ : K)
    (honto : ∀ x : K, Function.Surjective
      ((LevelSetFredholmCriticalValues.restrictedDerivative G f₂ x.val).coprod W.subtypeL))
    (U : Submodule ℂ F) [FiniteDimensional ℂ U]
    (S : K → F →L[ℂ] E × U)
    (hS : ∀ x : K, (FiniteComplexStabilizer.complexAugmented U (D x.val)).comp (S x) =
      ContinuousLinearMap.id ℂ F) :
    ∃ R : K → F →L[ℝ] E × W,
    ∃ hR : ∀ x : K, (((D x.val).restrictScalars ℝ).coprod
      (CurvatureCoefficient.coupling G T3 W x.val)).comp (R x) = ContinuousLinearMap.id ℝ F,
      UniformKernelOrientation.Package
        (fun x : K => D x.val) (fun x : K => CurvatureCoefficient.coupling G T3 W x.val)
        U R S hR hS := by
  have hex (x : K) : ∃ R : F →L[ℝ] E × W,
      (((D x.val).restrictScalars ℝ).coprod
        (CurvatureCoefficient.coupling G T3 W x.val)).comp R = ContinuousLinearMap.id ℝ F := by
    obtain ⟨S₀, hS₀⟩ := hsplit x.val x.property
    have hform (p : P) (v : E) : (fderiv ℝ G x.val) (p, v) =
        D x.val v + CurvatureCoefficient.coefficient G x.val p := by
      have hpair : (p, v) = (0, v) + (p, 0) := by simp
      have hv := congrArg (fun A : E →L[ℝ] F => A v) (hslice x.val x.property)
      change fderiv ℝ G x.val (0, v) = D x.val v at hv
      rw [hpair, map_add, hv]
      rfl
    obtain ⟨B, hB, _, ht⟩ := CurvatureStabilizationKernel.of_derivatives G f₂ x.val
      (fderiv ℝ G x.val) ((D x.val).restrictScalars ℝ)
      (CurvatureCoefficient.coefficient G x.val) hform
      (hG.differentiable (by simp) x.val).hasFDerivAt L (hsecond x.val x.property)
      T3 hr hl W.subtypeL
    have he : B = CurvatureCoefficient.coefficient G x.val := by
      apply ContinuousLinearMap.ext
      exact hB
    rw [he] at ht
    have hsG : Function.Surjective (fderiv ℝ G x.val) := fun y =>
      ⟨S₀ y, congrArg (fun A : F →L[ℝ] F => A y) hS₀⟩
    exact exists_rightInverse_coprod_of_fredholm_surjective
      ((D x.val).restrictScalars ℝ) (CurvatureCoefficient.coupling G T3 W x.val)
      (isFredholm_realification (D x.val) (hD x.val x.property)) (ht hsG (honto x))
  choose R hR using hex
  refine ⟨R, hR, ?_⟩
  exact UniformKernelOrientation.exists_package
    (fun x : K => D x.val) (fun x : K => CurvatureCoefficient.coupling G T3 W x.val)
    U R S hR hS (continuous_slice G D hG K hslice)
    ((CurvatureCoefficient.continuous_coupling G hG T3 W).comp continuous_subtype_val)
    (fun x => hD x.val x.property) x₀
    (fun x => (hi x.val x.property).trans (hi x₀.val x₀.property).symm)

end IndexTheory.FredholmOrientation.LocalCurvatureReference

#lint- only unusedArguments simpNF checkType synTaut
