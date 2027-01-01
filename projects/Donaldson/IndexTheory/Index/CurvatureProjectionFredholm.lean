import IndexTheory.Index.LevelSetFredholmCriticalValues
import IndexTheory.Index.CompactPerturbationFredholm
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CurvatureProjectionFredholm
open Set Topology
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Composition with a genuine two-sided curvature inverse transfers the actual
first-projection Fredholm index, then a compact correction preserves it.
The inverse is an explicit premise, not constructed by this theorem. -/
theorem two_curvature_derivatives [CompleteSpace (P × E)] [CompleteSpace Z]
    (G : P × E → F) (f1 f2 : P × E → Z) (L : P →L[ℝ] Z)
    (T3 : Z →L[ℝ] P)
    (hright : L.comp T3 = ContinuousLinearMap.id ℝ Z)
    (hleft : T3.comp L = ContinuousLinearMap.id ℝ P)
    (x : P × E)
    (hfirst : (LevelSetFredholmCriticalValues.restrictedDerivative G Prod.fst x).IsFredholm)
    (hsecond : HasFDerivAt f2 (-L.comp (ContinuousLinearMap.fst ℝ P E)) x)
    (hcompact : IsCompactOperator (fderiv ℝ f1 x - fderiv ℝ f2 x)) :
    (LevelSetFredholmCriticalValues.restrictedDerivative G f1 x).IsFredholm ∧
    (LevelSetFredholmCriticalValues.restrictedDerivative G f2 x).IsFredholm ∧
    (LevelSetFredholmCriticalValues.restrictedDerivative G f1 x).toLinearMap.index =
      (LevelSetFredholmCriticalValues.restrictedDerivative G Prod.fst x).toLinearMap.index ∧
    (LevelSetFredholmCriticalValues.restrictedDerivative G f2 x).toLinearMap.index =
      (LevelSetFredholmCriticalValues.restrictedDerivative G Prod.fst x).toLinearMap.index ∧
    (Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative G f2 x) ↔
      Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative G Prod.fst x)) := by
  let e : P ≃L[ℝ] Z := ContinuousLinearEquiv.equivOfInverse' L T3 hright hleft
  let n : P ≃L[ℝ] Z := e.trans (ContinuousLinearEquiv.neg ℝ)
  let p := LevelSetFredholmCriticalValues.restrictedDerivative G Prod.fst x
  let a := LevelSetFredholmCriticalValues.restrictedDerivative G f2 x
  let b := LevelSetFredholmCriticalValues.restrictedDerivative G f1 x
  have he : a = n.toContinuousLinearMap.comp p := by
    dsimp only [a,p,LevelSetFredholmCriticalValues.restrictedDerivative]
    rw [hsecond.fderiv,show fderiv ℝ (Prod.fst : P × E → P) x =
      ContinuousLinearMap.fst ℝ P E from (ContinuousLinearMap.fst ℝ P E).fderiv]
    rfl
  have ha : a.IsFredholm := he ▸ n.isFredholm.comp hfirst
  have hi : a.toLinearMap.index = p.toLinearMap.index := by
    have hz : n.toContinuousLinearMap.toLinearMap.index = 0 :=
      LinearMap.index_of_bijective n.bijective
    rw [he,n.isFredholm.index_comp hfirst,hz,zero_add]
  have hk : IsCompactOperator (b-a) := hcompact.comp_clm (fderiv ℝ G x).ker.subtypeL
  let : CompleteSpace (fderiv ℝ G x).ker :=
    (fderiv ℝ G x).isClosed_ker.completeSpace_coe
  have hab : a+(b-a)=b := by abel
  have hb : b.IsFredholm := by
    have h := isFredholm_add_compact a (b-a) ha hk
    rwa [hab] at h
  have hj : b.toLinearMap.index = a.toLinearMap.index := by
    have h := index_add_compact a (b-a) ha hk
    rwa [hab] at h
  refine ⟨hb,ha,hj.trans hi,hi,?_⟩
  change Function.Surjective a ↔ Function.Surjective p
  rw [he]
  constructor
  · intro h y
    obtain ⟨v,hv⟩ := h (n y)
    exact ⟨v,n.injective hv⟩
  · intro h
    exact n.surjective.comp h

end IndexTheory.Index.CurvatureProjectionFredholm
#lint- only unusedArguments simpNF synTaut
