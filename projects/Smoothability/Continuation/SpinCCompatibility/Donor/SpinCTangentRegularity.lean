import Continuation.SpinCCompatibility.Donor.SpinCMatrixCalculus
import Continuation.SpinCCompatibility.Donor.NativeSmoothRegularity
import Continuation.SpinCCompatibility.Donor.PointwiseSmoothness

/-! Selected native SpinC declarations at the preserved Integration pins.
Exact source revisions and adaptations are recorded in Evidence/donor-provenance.json. -/



namespace IndexTheory.Index.Spin4
noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology Matrix ComplexConjugate
open TwoFormRepresentation4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

def spinSymbolLeftInverse : SpinMatrix →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  symbol.leftInverse.toContinuousLinearMap

@[simp] theorem spinSymbolLeftInverse_symbol (v : EuclideanSpace ℝ (Fin 4)) :
    spinSymbolLeftInverse (symbol v) = v :=
  LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr symbol_injective) v

def spinAdjointCLM : SpinMatrix →L[ℝ] SpinMatrix :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r A => by simp }

theorem spinCTangentCLM_from_matrix (g : CliffordSpinC4) (v : EuclideanSpace ℝ (Fin 4)) :
    spinCTangentCLM g v =
      spinSymbolLeftInverse ((spinCMatrixRepresentation g : SpinMatrix) * symbol v *
        (spinCMatrixRepresentation g : SpinMatrix)ᴴ) := by
  have hu : (spinCMatrixRepresentation g : SpinMatrix) *
      (spinCMatrixRepresentation g : SpinMatrix)ᴴ = 1 :=
    (spinCMatrixRepresentation g).property.2
  have h := congrArg (fun A : SpinMatrix => A * (spinCMatrixRepresentation g : SpinMatrix)ᴴ)
    (spinCMatrixRepresentation_covariance g v)
  rw [mul_assoc (symbol (spinCTangentIsometry g v)), hu, mul_one] at h
  rw [h, spinSymbolLeftInverse_symbol]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*}

namespace SpinCCocycle4

set_option backward.isDefEq.respectTransparency false in
theorem contMDiffOn_tangentAction (C : SpinCCocycle4 I M ι) (i j : ι) :
    ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) ∞
      (fun y => spinCTangentCLM (C.transition i j y)) (C.baseSet i ∩ C.baseSet j) := by
  intro x hx
  apply contMDiffWithinAt_clm_of_pointwise
  intro v
  have hU := (C.contMDiffOn_matrix i j) x hx
  have ha : ContMDiffWithinAt I 𝓘(ℝ, SpinMatrix) ∞
      (fun y => (spinCMatrixRepresentation (C.transition i j y) : SpinMatrix)ᴴ)
      (C.baseSet i ∩ C.baseSet j) x := by
    have h : ContDiff ℝ ∞ spinAdjointCLM := by apply ContinuousLinearMap.contDiff
    exact h.contMDiff.contMDiffAt.comp_contMDiffWithinAt x hU
  have hmul : ContDiff ℝ ∞ (complexMatrixMulCLM 4) := by
    apply ContinuousLinearMap.contDiff
  have hl : ContMDiffWithinAt I 𝓘(ℝ, SpinMatrix) ∞ (fun y =>
      (spinCMatrixRepresentation (C.transition i j y) : SpinMatrix) * symbol v)
      (C.baseSet i ∩ C.baseSet j) x :=
    (hmul.contMDiff.contMDiffAt.comp_contMDiffWithinAt x hU).clm_apply contMDiffWithinAt_const
  have hm : ContMDiffWithinAt I 𝓘(ℝ, SpinMatrix) ∞ (fun y =>
      (spinCMatrixRepresentation (C.transition i j y) : SpinMatrix) * symbol v *
        (spinCMatrixRepresentation (C.transition i j y) : SpinMatrix)ᴴ)
      (C.baseSet i ∩ C.baseSet j) x :=
    (hmul.contMDiff.contMDiffAt.comp_contMDiffWithinAt x hl).clm_apply ha
  have hleft : ContDiff ℝ ∞ spinSymbolLeftInverse := by
    apply ContinuousLinearMap.contDiff
  simpa only [Function.comp_def, spinCTangentCLM_from_matrix] using
    hleft.contMDiff.contMDiffAt.comp_contMDiffWithinAt x hm

end SpinCCocycle4

end
end IndexTheory.Index.Spin4
