import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# Complex block one-forms in a fixed original decomposition

A fixed continuous complex-linear splitting assembles two complex operator-
valued real one-forms as one in the original full space. The assembly itself
is a continuous real-linear map, so it preserves smooth fields and their jets.
The product norm is used only as an intermediate norm; the resulting operator
acts in the original full-space norm. No isometry of the splitting is asserted.
-/

noncomputable section
namespace IndexTheory.SpinCIndex

variable {D F P N : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedSpace ℝ P] [IsScalarTower ℝ ℂ P]
  [NormedAddCommGroup N] [NormedSpace ℂ N] [NormedSpace ℝ N] [IsScalarTower ℝ ℂ N]

/-- Assemble the two one-forms through the SAME fixed complex splitting.
The entire assembly is bounded and real-linear in its pair of inputs. -/
def complexBlockOneForm (e : F ≃L[ℂ] (P × N)) :
    ((D →L[ℝ] (P →L[ℂ] P)) × (D →L[ℝ] (N →L[ℂ] N))) →L[ℝ]
      (D →L[ℝ] (F →L[ℂ] F)) :=
  let B := ((e.symm.arrowCongr e.symm).toContinuousLinearMap.comp
    (ContinuousLinearMap.prodMapL ℂ P P N N)).restrictScalars ℝ
  (ContinuousLinearMap.compL ℝ D ((P →L[ℂ] P) × (N →L[ℂ] N)) (F →L[ℂ] F) B).comp
    (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := D) (F := P →L[ℂ] P)
      (G := N →L[ℂ] N) ℝ).toContinuousLinearEquiv.toContinuousLinearMap

/-- The full-space value is the original split, the two original block
operators, and the SAME inverse split in the indicated order. -/
theorem complexBlockOneForm_apply (e : F ≃L[ℂ] (P × N))
    (a : D →L[ℝ] (P →L[ℂ] P)) (b : D →L[ℝ] (N →L[ℂ] N)) (v : D) (ξ : F) :
    complexBlockOneForm e (a, b) v ξ = e.symm (a v (e ξ).1, b v (e ξ).2) := rfl

end IndexTheory.SpinCIndex
