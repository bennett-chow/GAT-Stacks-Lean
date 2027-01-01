import IndexTheory.Index.LocalStableReferenceFamily
import IndexTheory.Index.CurvatureStableReference
import IndexTheory.Index.CurvatureCoefficient
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.CurvatureContinuousStableReference
open Set Topology
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Extract only actual smoothness, the SAME complex-operator restriction
and the actual original-domain splitting from the full geometry witness. -/
theorem pointwise_of_full_split
    (G : P × E → F) (x : P × E) (D : E →L[ℂ] F) (b : P → F)
    (Q R : (P × E →L[ℝ] F) → Prop)
    (hs : ContDiff ℝ ∞ G ∧ ∃ V : P × E →L[ℝ] F,
      (∀ p v, V (p,v) = D v + b p) ∧ Q V ∧ R V ∧ Function.Surjective V ∧
        HasFDerivAt G V x ∧ ∃ S : F →L[ℝ] P × E,
          V.comp S = ContinuousLinearMap.id ℝ F) :
    ContDiff ℝ ∞ G ∧
    (fderiv ℝ G x).comp (ContinuousLinearMap.inr ℝ P E) = D.restrictScalars ℝ ∧
    ∃ S : F →L[ℝ] P × E, (fderiv ℝ G x).comp S = ContinuousLinearMap.id ℝ F := by
  obtain ⟨hg,V,hv,_,_,_,hd,S,hS⟩ := hs
  refine ⟨hg,?_,S,?_⟩
  · rw [hd.fderiv]
    exact ComplexCurvatureStabilization.real_slice D V b hv
  · rwa [hd.fderiv]

/-- On the actual regular configuration locus, scalar restriction is an
isometric embedding. Thus the actual complex Dirac family is continuous
because its realification is the original derivative's spinor component. -/
theorem continuous_complex_on_regular
    (G : P × E → F) (D : P × E → E →L[ℂ] F) (u : E)
    (hG : ContDiff ℝ ∞ G)
    (hreal : ∀ x : P × E, u+x.2≠0 → G x=0 →
      (fderiv ℝ G x).comp (ContinuousLinearMap.inr ℝ P E) = (D x).restrictScalars ℝ) :
    Continuous (fun x : {x : P × E | u+x.2≠0 ∧ G x=0} => D x.val) := by
  apply (ContinuousLinearMap.restrictScalarsIsometry ℂ E F ℝ ℝ).isEmbedding.continuous_iff.mpr
  have he : (fun x : {x : P × E | u+x.2≠0 ∧ G x=0} => (D x.val).restrictScalars ℝ) =
      fun x => (fderiv ℝ G x.val).comp (ContinuousLinearMap.inr ℝ P E) := by
    funext x
    exact (hreal x.val x.property.1 x.property.2).symm
  change Continuous (fun x : {x : P × E | u+x.2≠0 ∧ G x=0} => (D x.val).restrictScalars ℝ)
  rw [he]
  exact ((hG.continuous_fderiv (by simp)).comp continuous_subtype_val).clm_comp continuous_const

/-- Genuine local continuous stable comparison at each actual regular SW
point. The same original real W is retained, the complex reference and
both continuous local inverse families are produced, and the coefficient
family is the specified derivative component. T3 and W-surjectivity remain
honest inputs. -/
theorem of_pointwise_data
    (G : P × E → F) (D : P × E → E →L[ℂ] F) (u : E)
    (f₂ : P × E → Z) (L : P →L[ℝ] Z)
    (hpoint : ∀ x : P × E, u+x.2≠0 → G x=0 →
      ContDiff ℝ ∞ G ∧
      (fderiv ℝ G x).comp (ContinuousLinearMap.inr ℝ P E) = (D x).restrictScalars ℝ ∧
      ∃ S : F →L[ℝ] P × E, (fderiv ℝ G x).comp S = ContinuousLinearMap.id ℝ F)
    (hD : ∀ x, (D x).IsFredholm) (hE : CompleteSpace E)
    (hsecond : ∀ x, HasFDerivAt f₂ (-L.comp (ContinuousLinearMap.fst ℝ P E)) x)
    (T3 : Z →L[ℝ] P)
    (hr : L.comp T3 = ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L = ContinuousLinearMap.id ℝ P)
    (W : Submodule ℝ Z) [FiniteDimensional ℝ W]
    (x₀ : P × E) (hn : u+x₀.2≠0) (hz : G x₀=0)
    (honto : Function.Surjective
      ((LevelSetFredholmCriticalValues.restrictedDerivative G f₂ x₀).coprod W.subtypeL)) :
    ∃ U : Submodule ℂ F, FiniteDimensional ℂ U ∧
      LocalStableReferenceFamily.Package
        (fun x : {x : P × E | u+x.2≠0 ∧ G x=0} => D x.val)
        (fun x : {x : P × E | u+x.2≠0 ∧ G x=0} => CurvatureCoefficient.coupling G T3 W x.val)
        U ⟨x₀,hn,hz⟩ := by
  let : CompleteSpace E := hE
  let : CompleteSpace W := FiniteDimensional.complete ℝ W
  obtain ⟨hg,hreal,S₀,hS₀⟩ := hpoint x₀ hn hz
  have hd : Continuous (fun x : {x : P × E | u+x.2≠0 ∧ G x=0} => D x.val) :=
    continuous_complex_on_regular G D u hg (fun x hn hz => (hpoint x hn hz).2.1)
  have hform (p : P) (v : E) :
      (fderiv ℝ G x₀) (p,v) = D x₀ v + CurvatureCoefficient.coefficient G x₀ p := by
    have hv : (fderiv ℝ G x₀) (0,v) = D x₀ v :=
      congrArg (fun T : E →L[ℝ] F => T v) hreal
    rw [show (p,v) = (0,v)+(p,0) by simp, map_add,hv]
    rfl
  have hfull : ContDiff ℝ ∞ G ∧ ∃ V : P × E →L[ℝ] F,
      (∀ p v, V (p,v) = D x₀ v + CurvatureCoefficient.coefficient G x₀ p) ∧
      True ∧ True ∧ Function.Surjective V ∧ HasFDerivAt G V x₀ ∧
      ∃ S : F →L[ℝ] P × E, V.comp S = ContinuousLinearMap.id ℝ F :=
    ⟨hg,fderiv ℝ G x₀,hform,trivial,trivial,
      fun y => ⟨S₀ y,congrArg (fun A : F →L[ℝ] F => A y) hS₀⟩,
      (hg.differentiable (by simp)).differentiableAt.hasFDerivAt,S₀,hS₀⟩
  obtain ⟨B,hB,_,_,_,U,hU,S,hS,_,R,hR,_,_,_⟩ :=
    CurvatureStableReference.of_full_split G f₂ x₀ (D x₀) (hD x₀) hE
      (CurvatureCoefficient.coefficient G x₀) (fun _ => True) (fun _ => True) hfull
      L (hsecond x₀) T3 hr hl W honto
  have he : B = CurvatureCoefficient.coefficient G x₀ := by ext p; exact hB p
  subst B
  let : FiniteDimensional ℂ U := hU
  let : CompleteSpace U := FiniteDimensional.complete ℂ U
  exact ⟨U,hU,LocalStableReferenceFamily.exists_package
    (fun x : {x : P × E | u+x.2≠0 ∧ G x=0} => D x.val)
    (fun x : {x : P × E | u+x.2≠0 ∧ G x=0} => CurvatureCoefficient.coupling G T3 W x.val)
    hd ((CurvatureCoefficient.continuous_coupling G hg T3 W).comp continuous_subtype_val)
    U ⟨x₀,hn,hz⟩ R S hR hS⟩
end IndexTheory.Index.CurvatureContinuousStableReference
#lint- only unusedArguments simpNF synTaut
