import IndexTheory.Index.CalibratedKernelOrientation
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.UniformStableRanks
open Module
variable {E F W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (D : E →L[ℂ] F) (C : W →L[ℝ] F) (U : Submodule ℂ F)
  (R : F →L[ℝ] E × W) (S : F →L[ℂ] E × U)
  (hR : ((D.restrictScalars ℝ).coprod C).comp R = ContinuousLinearMap.id ℝ F)
  (hS : (FiniteComplexStabilizer.complexAugmented U D).comp S = ContinuousLinearMap.id ℂ F)

include hS in
/-- The SAME genuine complex reference kernel has its actual analytic
index rank, with surjectivity discharged by the complex bounded inverse. -/
theorem complex_rank [FiniteDimensional ℂ U] (hf : D.IsFredholm) :
    (finrank ℂ (FiniteComplexStabilizer.complexAugmented U D).ker : ℤ) =
      D.toLinearMap.index + finrank ℂ U := by
  apply FiniteComplexStabilizer.referenceKernel_dimension U D hf
  intro y
  refine ⟨S y,?_⟩
  exact congrArg (fun A : F →L[ℂ] F => A y) hS

include hR hS in
/-- Actual stable kernel comparison, including the original real W,
proves the twice-complex-index rank formula. -/
theorem real_rank [FiniteDimensional ℝ W] [FiniteDimensional ℂ U] (hf : D.IsFredholm) :
    (finrank ℝ ((D.restrictScalars ℝ).coprod C).ker : ℤ) =
      2*D.toLinearMap.index + finrank ℝ W := by
  let : FiniteDimensional ℂ (FiniteComplexStabilizer.complexAugmented U D).ker :=
    FiniteComplexStabilizer.finiteDimensional_referenceKernel U D hf
  let : FiniteDimensional ℝ ((D.restrictScalars ℝ).coprod C).ker :=
    RealComplexStableOrientation.finiteDimensional_kernel D C U R S hR hS
  let : FiniteDimensional ℝ U := FiniteDimensional.trans ℝ ℂ U
  let : FiniteDimensional ℝ (FiniteComplexStabilizer.complexAugmented U D).ker :=
    FiniteDimensional.trans ℝ ℂ _
  have hd := (StableKernelComparison.realComplexEquivalence D C U R S hR hS).toLinearEquiv.finrank_eq
  rw [finrank_prod,finrank_prod,finrank_real_of_complex,finrank_real_of_complex] at hd
  have hc := complex_rank D U S hS hf
  omega

/-- Fixed original complex index gives a fixed literal real kernel rank. -/
theorem real_rank_eq {B : Type*}
    (Df : B → E →L[ℂ] F) (Cf : B → W →L[ℝ] F)
    (Rf : B → F →L[ℝ] E × W) (Sf : B → F →L[ℂ] E × U)
    (hr : ∀ x, (((Df x).restrictScalars ℝ).coprod (Cf x)).comp (Rf x) = ContinuousLinearMap.id ℝ F)
    (hs : ∀ x, (FiniteComplexStabilizer.complexAugmented U (Df x)).comp (Sf x) = ContinuousLinearMap.id ℂ F)
    [FiniteDimensional ℝ W] [FiniteDimensional ℂ U]
    (hf : ∀ x, (Df x).IsFredholm) (x y : B)
    (hi : (Df x).toLinearMap.index = (Df y).toLinearMap.index) :
    finrank ℝ (((Df x).restrictScalars ℝ).coprod (Cf x)).ker =
      finrank ℝ (((Df y).restrictScalars ℝ).coprod (Cf y)).ker := by
  have hx := real_rank (Df x) (Cf x) U (Rf x) (Sf x) (hr x) (hs x) (hf x)
  have hy := real_rank (Df y) (Cf y) U (Rf y) (Sf y) (hr y) (hs y) (hf y)
  omega

/-- Fixed original complex index gives a fixed genuine complex reference rank. -/
theorem complex_rank_eq {B : Type*}
    (Df : B → E →L[ℂ] F) (Sf : B → F →L[ℂ] E × U)
    (hs : ∀ x, (FiniteComplexStabilizer.complexAugmented U (Df x)).comp (Sf x) = ContinuousLinearMap.id ℂ F)
    [FiniteDimensional ℂ U] (hf : ∀ x, (Df x).IsFredholm) (x y : B)
    (hi : (Df x).toLinearMap.index = (Df y).toLinearMap.index) :
    finrank ℂ (FiniteComplexStabilizer.complexAugmented U (Df x)).ker =
      finrank ℂ (FiniteComplexStabilizer.complexAugmented U (Df y)).ker := by
  have hx := complex_rank (Df x) U (Sf x) (hs x) (hf x)
  have hy := complex_rank (Df y) U (Sf y) (hs y) (hf y)
  omega
end IndexTheory.Index.UniformStableRanks
#lint- only unusedArguments simpNF synTaut
