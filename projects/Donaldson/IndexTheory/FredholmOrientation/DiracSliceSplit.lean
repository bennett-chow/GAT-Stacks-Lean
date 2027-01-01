import IndexTheory.Index.FiniteCokernelSurjectivity
import IndexTheory.Index.FredholmRealification
import Mathlib.Tactic.Linter

/-! A surjective derivative with a genuine Fredholm Dirac slice has a bounded
right inverse. This specializes the existing finite-cokernel construction;
it does not assume that arbitrary Banach surjections split. -/

noncomputable section

namespace IndexTheory.FredholmOrientation.DiracSliceSplit

open IndexTheory.Index

variable {P E F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem of_surjective (D : E →L[ℂ] F) (V : P × E →L[ℝ] F)
    (hD : D.IsFredholm)
    (hslice : V.comp (ContinuousLinearMap.inr ℝ P E) = D.restrictScalars ℝ)
    (hs : Function.Surjective V) :
    ∃ R : F →L[ℝ] P × E, V.comp R = ContinuousLinearMap.id ℝ F := by
  let B := V.comp (ContinuousLinearMap.inl ℝ P E)
  have hv (p : P) (v : E) : V (p, v) = D v + B p := by
    have hpair : (p, v) = (0, v) + (p, 0) := by simp
    have hi := congrArg (fun A : E →L[ℝ] F => A v) hslice
    change V (0, v) = D v at hi
    rw [hpair, map_add, hi]
    rfl
  have ha : Function.Surjective ((D.restrictScalars ℝ).coprod B) := by
    intro y
    obtain ⟨x, hx⟩ := hs y
    exact ⟨(x.2, x.1), (hv x.1 x.2).symm.trans hx⟩
  obtain ⟨R, hR⟩ := exists_rightInverse_coprod_of_fredholm_surjective
    (D.restrictScalars ℝ) B (isFredholm_realification D hD) ha
  refine ⟨(ContinuousLinearEquiv.prodComm ℝ E P).toContinuousLinearMap.comp R, ?_⟩
  apply ContinuousLinearMap.ext
  intro y
  change V ((R y).2, (R y).1) = y
  rw [hv]
  exact congrArg (fun A : F →L[ℝ] F => A y) hR

end IndexTheory.FredholmOrientation.DiracSliceSplit

#lint- only unusedArguments simpNF checkType synTaut
