import SpinCIndex.evidence.ProPairedCurvatureConsumer
import IndexTheory.Index.SpinCIntrinsicCurvatureAction4

/-! Recover the individual intrinsic chiral potentials from a full operator
match. Equality merely of supertraces would not suffice for these statements. -/

noncomputable section
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.Index.Spin4.IntrinsicCurvatureAction4
open IndexTheory.SpinCIndex.ProChiralAlgebraConsumer
open IndexTheory.SpinCIndex.ProGradedCoefficientConsumer
open IndexTheory.SpinCIndex.ProGradedFrameConsumer
open IndexTheory.SpinCIndex.ProPairedCurvatureConsumer

namespace IndexTheory.SpinCIndex.ProIntrinsicPotentialAlgebraConsumer

/-- The full chiral block retains both original operators. -/
theorem originalChiralAlgebraBlock_injective :
    Function.Injective originalChiralAlgebraBlock := by
  intro A B h
  let e := originalChiralSplit.toContinuousLinearEquiv
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro v
    have hv := congrArg (fun T : OriginalFiberEnd => (e (T (e.symm (v, 0)))).1) h
    simpa only [e, originalChiralAlgebraBlock, complexChiralBlock_apply,
      ContinuousLinearEquiv.apply_symm_apply] using hv
  · apply ContinuousLinearMap.ext
    intro v
    have hv := congrArg (fun T : OriginalFiberEnd => (e (T (e.symm (0, v)))).2) h
    simpa only [e, originalChiralAlgebraBlock, complexChiralBlock_apply,
      ContinuousLinearEquiv.apply_symm_apply] using hv

/-- The positive restriction of the heat potential has the prescribed negative
scalar and determinant half-curvature signs. -/
theorem positiveAction_diracPotential (s : ℝ) (F : Fin 6 → ℂ) (v : positiveSpinors) :
    positiveActionMatrixCLM (diracPotential s F) v =
      -(((s : ℂ) / 4) • v + (1 / 2 : ℂ) • positiveTwoFormAction F v) := by
  change positiveSpinorEquiv (positiveProjection
    ((diracPotential s F).toEuclideanLin (v : SpinorFiber))) = _
  have hv : positiveSpinorEquiv (positiveProjection (v : SpinorFiber)) = v :=
    positiveSpinorEquiv.apply_symm_apply v
  have hF : positiveSpinorEquiv (positiveProjection
      ((twoFormClifford F).toEuclideanLin (v : SpinorFiber))) = positiveTwoFormAction F v :=
    positiveSpinorEquiv.apply_symm_apply (positiveTwoFormAction F v)
  simp only [diracPotential, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply, hv, hF]
  simp only [neg_div, neg_smul, neg_add]

/-- The same sign and half-curvature convention on the original negative block. -/
theorem negativeAction_diracPotential (s : ℝ) (F : Fin 6 → ℂ) (v : negativeSpinors) :
    negativeActionMatrixCLM (diracPotential s F) v =
      -(((s : ℂ) / 4) • v + (1 / 2 : ℂ) • negativeTwoFormAction F v) := by
  change negativeSpinorEquiv (negativeProjection
    ((diracPotential s F).toEuclideanLin (v : SpinorFiber))) = _
  have hv : negativeSpinorEquiv (negativeProjection (v : SpinorFiber)) = v :=
    negativeSpinorEquiv.apply_symm_apply v
  have hF : negativeSpinorEquiv (negativeProjection
      ((twoFormClifford F).toEuclideanLin (v : SpinorFiber))) = negativeTwoFormAction F v :=
    negativeSpinorEquiv.apply_symm_apply (negativeTwoFormAction F v)
  simp only [diracPotential, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply, hv, hF]
  simp only [neg_div, neg_smul, neg_add]

/-- A full potential match identifies both chiral operators, not just their traces. -/
theorem originalPairPotential_of_full_match (K : OriginalChiralEndPair)
    (s : ℝ) (F : Fin 6 → ℂ)
    (h : originalChiralAlgebraBlock (-K) =
      (diracPotential s F).toEuclideanLin.toContinuousLinearMap) :
    (∀ v, K.1 v = ((s : ℂ) / 4) • v + (1 / 2 : ℂ) • positiveTwoFormAction F v) ∧
    (∀ v, K.2 v = ((s : ℂ) / 4) • v + (1 / 2 : ℂ) • negativeTwoFormAction F v) := by
  have hk := originalChiralAlgebraBlock_injective
    (h.trans (originalChiralAlgebraBlock_diracPotential s F).symm)
  constructor
  · intro v
    have hv := congrArg (fun B : OriginalChiralEndPair => B.1 v) hk
    simpa only [Prod.fst_neg, neg_apply,
      positiveAction_diracPotential, neg_inj] using hv
  · intro v
    have hv := congrArg (fun B : OriginalChiralEndPair => B.2 v) hk
    simpa only [Prod.snd_neg, neg_apply,
      negativeAction_diracPotential, neg_inj] using hv

#check @originalChiralAlgebraBlock_injective
#print axioms originalChiralAlgebraBlock_injective
#check @positiveAction_diracPotential
#print axioms positiveAction_diracPotential
#check @negativeAction_diracPotential
#print axioms negativeAction_diracPotential
#check @originalPairPotential_of_full_match
#print axioms originalPairPotential_of_full_match

end IndexTheory.SpinCIndex.ProIntrinsicPotentialAlgebraConsumer
