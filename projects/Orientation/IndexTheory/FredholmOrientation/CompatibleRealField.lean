import IndexTheory.FredholmOrientation.S06FieldInterface
import Mathlib.Tactic.Linter

/-! Compatibility with Pro's explicitly supplied real normed-space instances.
The scalar-tower laws identify them with restriction of the original complex
structures; the functions, topology, kernels and supplied points are retained. -/

namespace IndexTheory.FredholmOrientation.CompatibleRealField

open S06FieldInterface

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [rE : NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [rF : NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The entire R5 predicate agrees for the compatible real instances in
Pro's type-variable block. No replacement configuration space is introduced. -/
theorem near_iff (G : P × E → F) (f : P × E → Z) (u : E) (η : Z) :
    @KernelOrientationNear P E F Z _ _ _ (NormedSpace.complexToReal (E := E)) _
      (NormedSpace.complexToReal (E := F)) _ _ _ G f u η ↔
        KernelOrientationNear G f u η := by
  have hE : NormedSpace.restrictScalars ℝ ℂ E = rE := NormedSpace.restrictScalars_eq ℝ ℂ
  have hF : NormedSpace.restrictScalars ℝ ℂ F = rF := NormedSpace.restrictScalars_eq ℝ ℂ
  cases hE
  cases hF
  rfl

end IndexTheory.FredholmOrientation.CompatibleRealField

#lint- only unusedArguments simpNF checkType synTaut
