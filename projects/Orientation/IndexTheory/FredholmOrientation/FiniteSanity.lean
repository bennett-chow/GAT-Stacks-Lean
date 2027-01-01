import IndexTheory.FredholmOrientation.GlobalField
import Mathlib.Tactic.Linter

/-! Nonvacuity of the public field factory: D = 0 on the complex line,
W is the complex line regarded as a real plane, and C is the real identity.
The actual complex operator has nonzero kernel and cokernel and is not
surjective, whereas its real augmentation is surjective. -/

noncomputable section

namespace IndexTheory.FredholmOrientation.FiniteSanity

open IndexTheory.Index

def referenceInverse : ℂ →L[ℂ] ℂ × (⊤ : Submodule ℂ ℂ) :=
  (0 : ℂ →L[ℂ] ℂ).prod
    ((ContinuousLinearMap.id ℂ ℂ).codRestrict ⊤ (fun _ => Submodule.mem_top))

theorem real_split :
    (((0 : ℂ →L[ℂ] ℂ).restrictScalars ℝ).coprod (ContinuousLinearMap.id ℝ ℂ)).comp
      (ContinuousLinearMap.inr ℝ ℂ ℂ) = ContinuousLinearMap.id ℝ ℂ := by
  apply ContinuousLinearMap.ext
  intro z
  simp

theorem complex_split :
    (FiniteComplexStabilizer.complexAugmented (⊤ : Submodule ℂ ℂ) (0 : ℂ →L[ℂ] ℂ)).comp
      referenceInverse = ContinuousLinearMap.id ℂ ℂ := by
  apply ContinuousLinearMap.ext
  intro z
  simp [FiniteComplexStabilizer.complexAugmented, referenceInverse]

theorem complex_fredholm : (0 : ℂ →L[ℂ] ℂ).IsFredholm :=
  ContinuousLinearMap.IsIdempotentElem.isFredholm (f := (0 : ℂ →L[ℂ] ℂ))
    (by simp [IsIdempotentElem])

theorem complex_not_surjective : ¬ Function.Surjective (0 : ℂ →L[ℂ] ℂ) := by
  intro h
  obtain ⟨z, hz⟩ := h 1
  have hzero : (0 : ℂ) = 1 := hz
  exact zero_ne_one hzero

/-- A genuine, nonempty constant-family instance with D not surjective.
The factory applies over every topological base, including a point. -/
theorem constant {B : Type*} [TopologicalSpace B] :
    UniformContinuousKernelOrientation.Package
      (fun _ : B => (0 : ℂ →L[ℂ] ℂ))
      (fun _ : B => ContinuousLinearMap.id ℝ ℂ) (⊤ : Submodule ℂ ℂ)
      (fun _ : B => ContinuousLinearMap.inr ℝ ℂ ℂ)
      (fun _ : B => referenceInverse) (fun _ => real_split) (fun _ => complex_split) := by
  apply GlobalField.of_reference _ _ _ _ _ _ _ continuous_const continuous_const
    (fun _ => complex_fredholm) 0
  intro x
  simp [LinearMap.index_eq_of_finiteDimensional]

/-- The same instance on a one-point parameter space. -/
theorem point :
    UniformContinuousKernelOrientation.Package
      (fun _ : PUnit => (0 : ℂ →L[ℂ] ℂ))
      (fun _ : PUnit => ContinuousLinearMap.id ℝ ℂ) (⊤ : Submodule ℂ ℂ)
      (fun _ : PUnit => ContinuousLinearMap.inr ℝ ℂ ℂ)
      (fun _ : PUnit => referenceInverse) (fun _ => real_split) (fun _ => complex_split) :=
  constant

end IndexTheory.FredholmOrientation.FiniteSanity

#lint- only unusedArguments simpNF checkType synTaut
