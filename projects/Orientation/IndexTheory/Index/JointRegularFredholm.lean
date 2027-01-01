import IndexTheory.Index.RegularFiberLinear
import Mathlib.Tactic.Linter

/-! Actual Fredholmness of the joint derivative at an original regular
restricted level point. The kernel, right inverse and quotient topology
come from the existing split construction, not a substitute domain. -/

noncomputable section
set_option Elab.async false

namespace IndexTheory.Index.JointRegularFredholm
open Set Topology

variable {E F Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem fredholm_of_split_finite (D : E →L[ℝ] F) (R : F →L[ℝ] E)
    (hR : D.comp R = ContinuousLinearMap.id ℝ F)
    (hfin : FiniteDimensional ℝ D.ker) : D.IsFredholm := by
  let e := SplitSubmersionLevelSet.splitEquiv D R hR
  have hopen : IsOpenMap D := by
    change IsOpenMap ((Prod.snd : D.ker × F → F) ∘ e)
    exact isOpenMap_snd.comp e.toHomeomorph.isOpenMap
  have hs : Function.Surjective D := by
    intro y
    exact ⟨R y, congrArg (fun L : F →L[ℝ] F => L y) hR⟩
  have hcompl : D.ker.ClosedComplemented :=
    ⟨SplitSubmersionLevelSet.kernelProjection D R hR,
      SplitSubmersionLevelSet.kernelProjection_apply_ker D R hR⟩
  exact (hopen.isQuotientMap D.continuous hs).isFredholm hcompl hfin

/-- Regularity of the literal restricted operator gives Fredholmness,
surjectivity and the SAME index for the actual joint operator. -/
theorem joint_regular (A : E →L[ℝ] F) (B : E →L[ℝ] Z)
    (R : F →L[ℝ] E) (hR : A.comp R = ContinuousLinearMap.id ℝ F)
    (hK : (B.comp A.ker.subtypeL).IsFredholm)
    (hs : Function.Surjective (B.comp A.ker.subtypeL)) :
    (A.prod B).IsFredholm ∧ Function.Surjective (A.prod B) ∧
      (A.prod B).toLinearMap.index = (B.comp A.ker.subtypeL).toLinearMap.index := by
  obtain ⟨T,hT,hfin,hdim⟩ := RegularFiberLinear.exists_combined_regular_data A B R hR hK hs
  have hsurj : Function.Surjective (A.prod B) := by
    intro y
    exact ⟨T y, congrArg (fun L : F × Z →L[ℝ] F × Z => L y) hT⟩
  refine ⟨fredholm_of_split_finite (A.prod B) T hT hfin,hsurj,?_⟩
  exact (LinearMap.index_of_surjective hsurj).trans hdim

end IndexTheory.Index.JointRegularFredholm
#lint- only unusedArguments simpNF checkType synTaut
