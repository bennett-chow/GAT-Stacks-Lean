import IndexTheory.FredholmOrientation.CurvatureIndexFromDirac
import IndexTheory.FredholmOrientation.DiracSliceSplit
import IndexTheory.Index.JointRegularFredholm
import Mathlib.Tactic.Linter

/-! Rank comparisons for the original joint derivative and any actual
finite model of its kernel. These are independent of orientation choices
and can be used by the recipient to match the R5 field to its atlas model. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.FredholmOrientation.JointDiracIndex

open Module IndexTheory.Index LevelSetFredholmCriticalValues

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Local regularity gives the genuine joint index and actual kernel rank.
No splitting, restricted-curvature index, orientation or model is an input. -/
theorem regular
    (G : P × E → F) (f₁ f₂ : P × E → Z) (L : P →L[ℝ] Z)
    (T3 : Z →L[ℝ] P)
    (hr : L.comp T3 = ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L = ContinuousLinearMap.id ℝ P)
    (x : P × E) (D : E →L[ℂ] F) (hD : D.IsFredholm)
    (hslice : (fderiv ℝ G x).comp (ContinuousLinearMap.inr ℝ P E) = D.restrictScalars ℝ)
    (hsecond : HasFDerivAt f₂ (-L.comp (ContinuousLinearMap.fst ℝ P E)) x)
    (hc : IsCompactOperator (fderiv ℝ f₁ x - fderiv ℝ f₂ x))
    (hs : Function.Surjective ((fderiv ℝ G x).prod (fderiv ℝ f₁ x))) :
    let A := (fderiv ℝ G x).prod (fderiv ℝ f₁ x)
    A.IsFredholm ∧ A.toLinearMap.index = 2 * D.toLinearMap.index ∧
      (finrank ℝ A.ker : ℤ) = 2 * D.toLinearMap.index := by
  have hG : Function.Surjective (fderiv ℝ G x) := by
    intro y
    obtain ⟨v, hv⟩ := hs (y, 0)
    exact ⟨v, congrArg Prod.fst hv⟩
  have hrestricted : Function.Surjective (restrictedDerivative G f₁ x) := by
    intro z
    obtain ⟨v, hv⟩ := hs (0, z)
    exact ⟨⟨v, congrArg Prod.fst hv⟩, congrArg Prod.snd hv⟩
  obtain ⟨R, hR⟩ := DiracSliceSplit.of_surjective D (fderiv ℝ G x) hD hslice hG
  have hi := CurvatureIndexFromDirac.curvature_pair G f₁ f₂ L T3 hr hl x
    D hD hslice hG hsecond hc
  have hj := JointRegularFredholm.joint_regular (fderiv ℝ G x) (fderiv ℝ f₁ x)
    R hR hi.1 hrestricted
  have hind := hj.2.2.trans hi.2.2.1
  exact ⟨hj.1, hind, (LinearMap.index_of_surjective hs).symm.trans hind⟩

/-- The natural rank of ANY actual finite kernel model is determined by
the same analytic index. This does not select or alter its orientation. -/
theorem model_rank {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (k : ℤ) (hs : Function.Surjective A)
    (hi : A.toLinearMap.index = 2 * k) (n : ℕ)
    (e : (Fin n → ℝ) ≃L[ℝ] A.ker) :
    (n : ℤ) = 2 * k ∧ n = (2 * k).toNat := by
  have hn : (n : ℤ) = 2 * k := by
    rw [LinearMap.index_of_surjective hs, ← e.toLinearEquiv.finrank_eq] at hi
    simpa using hi
  exact ⟨hn, by rw [← hn]; simp⟩

end IndexTheory.FredholmOrientation.JointDiracIndex

#lint- only unusedArguments simpNF checkType synTaut
