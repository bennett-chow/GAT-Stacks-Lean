import IndexTheory.Index.SplitFiniteKernelBundle
import IndexTheory.Index.RegularFredholmKernelOrientation
import Mathlib.Tactic.Linter

/-! Construct the actual whole regular-kernel bundle from the continuous
Fredholm family and its original index. No bundle witness or right inverse
is an input. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.RegularFredholmKernelBundle
open Set Topology Bundle
variable {B E F : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem of_family (A : B → E →L[ℝ] F) (hA : Continuous A)
    (hFred : ∀ b, (A b).IsFredholm) (hreg : ∀ b, Function.Surjective (A b))
    (ind : ℤ) (hi : ∀ b, (A b).toLinearMap.index = ind) :
    ∃ n : ℕ, ∃ V : VectorBundleCore ℝ B (Fin n → ℝ) B,
      ∃ H : V.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal A,
      ∃ e : ∀ b, (Fin n → ℝ) ≃L[ℝ] (A b).ker,
        (∀ b v, (H ⟨b,v⟩).val.2 = (e b v : E)) ∧
        (∀ z, (H z).val.1 = z.1) ∧
        (∀ b : B, (n : ℤ) = (Module.finrank ℝ (A b).ker : ℤ) ∧ (n : ℤ) = ind) := by
  apply SplitFiniteKernelBundle.of_family A hA
    (fun b => ⟨RegularFredholmKernelOrientation.rightInverse (A b) (hFred b),
      RegularFredholmKernelOrientation.comp_rightInverse (A b) (hFred b) (hreg b)⟩)
    (fun b => (hFred b).finite_ker) ind
  intro b
  exact (LinearMap.index_of_surjective (hreg b)).symm.trans (hi b)

end IndexTheory.Index.RegularFredholmKernelBundle
#lint- only unusedArguments simpNF checkType synTaut
