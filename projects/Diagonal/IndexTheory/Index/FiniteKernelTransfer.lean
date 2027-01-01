import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linter
namespace IndexTheory.Index.FiniteKernelTransfer
/-- A faithful linear map into a finite operator kernel proves finite
-dimensionality of the original kernel, without any regularity converse. -/
theorem of_injective_kernel_map {P E Z W : Type*}
    [AddCommMonoid P] [Module ℝ P] [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid Z] [Module ℝ Z] [AddCommMonoid W] [Module ℝ W]
    (D : P →ₗ[ℝ] Z) (T : E →ₗ[ℝ] W) (J : P →ₗ[ℝ] E)
    (hJ : Function.Injective J)
    (h : ∀ p, D p = 0 → T (J p) = 0)
    [Module.Finite ℝ T.ker] : Module.Finite ℝ D.ker := by
  let L : D.ker →ₗ[ℝ] T.ker :=
    { toFun := fun p => ⟨J p.1,h p.1 p.2⟩
      map_add' := fun p q => Subtype.ext (map_add J p.1 q.1)
      map_smul' := fun r p => Subtype.ext (map_smul J r p.1) }
  let := Module.addCommMonoidToAddCommGroup ℝ (M := T.ker)
  apply Module.Finite.of_injective L
  intro p q hpq
  exact Subtype.ext (hJ (congrArg Subtype.val hpq))
end IndexTheory.Index.FiniteKernelTransfer
#lint- only unusedArguments simpNF synTaut
