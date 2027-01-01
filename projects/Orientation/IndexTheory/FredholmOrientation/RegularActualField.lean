import IndexTheory.FredholmOrientation.ActualField
import Mathlib.Tactic.Linter

/-! Enrich the actual continuous field by its regular Fredholm operator
facts. The prescribed rank is identified with the actual analytic index. -/

noncomputable section

namespace IndexTheory.FredholmOrientation.RegularActualField

open Module IndexTheory.Index

variable {B E F : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Exists (A : B → E →L[ℝ] F) (ind : ℤ) : Prop :=
  Continuous A ∧
    (∀ b, (A b).IsFredholm ∧ Function.Surjective (A b) ∧ (A b).toLinearMap.index = ind) ∧
    ActualField.Exists A ind

/-- No separate numerical index premise is added: regularity and the
original whole-kernel model determine the analytic index. -/
theorem of_regular (A : B → E →L[ℝ] F) (hA : Continuous A)
    (hFred : ∀ b, (A b).IsFredholm) (hreg : ∀ b, Function.Surjective (A b))
    (ind : ℤ) (hfield : ActualField.Exists A ind) : Exists A ind := by
  refine ⟨hA, ?_, hfield⟩
  obtain ⟨m, _, _, e, _, _, _, hm, _⟩ := hfield
  intro b
  refine ⟨hFred b, hreg b, ?_⟩
  rw [LinearMap.index_of_surjective (hreg b), ← (e b).toLinearEquiv.finrank_eq]
  simpa using hm b

end IndexTheory.FredholmOrientation.RegularActualField

#lint- only unusedArguments simpNF checkType synTaut
