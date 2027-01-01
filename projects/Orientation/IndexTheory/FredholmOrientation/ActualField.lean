import IndexTheory.Index.GivenKernelOrientationSection
import IndexTheory.Index.SplitFiniteKernelBundle
import Mathlib.Tactic.Linter

/-! A compact existential interface for the owner's actual kernel-cover
notion. It records the whole bundle homeomorphism and literal fiber maps.
This facade asserts existence; the exact stabilized construction is exported
separately by `RegularField.of_reference`. -/

noncomputable section

namespace IndexTheory.FredholmOrientation.ActualField

open Set Topology Bundle IndexTheory.Index
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology

variable {B X Y : Type*} [TopologicalSpace B]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A continuous orientation section of the literal kernel bundle, with its
actual ambient total space and prescribed rank integer at each base point.
The producer separately identifies this integer with the genuine index. -/
def Exists (A : B → X →L[ℝ] Y) (ind : ℤ) : Prop :=
  ∃ n : ℕ, ∃ Z : VectorBundleCore ℝ B (Fin n → ℝ) B,
    ∃ H : Z.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal A,
    ∃ e : ∀ b, (Fin n → ℝ) ≃L[ℝ] (A b).ker,
    ∃ o : ∀ b, Orientation ℝ (A b).ker (Fin n),
      (∀ b v, (H ⟨b, v⟩).val.2 = (e b v : X)) ∧
      (∀ z, (H z).val.1 = z.1) ∧
      (∀ b : B, (n : ℤ) = ind) ∧
      Continuous (GivenKernelOrientationSection.sectionRay A Z e (by simp) o)

/-- Empty loci require neither a base point nor a nonnegative index. The
rank equation is asserted at actual base points, so remains vacuous here. -/
theorem of_empty [IsEmpty B] [CompleteSpace X] (A : B → X →L[ℝ] Y) (ind : ℤ) :
    Exists A ind := by
  obtain ⟨n, Z, H, e, he, hbase, hn⟩ := SplitFiniteKernelBundle.of_family A
    (continuous_iff_continuousAt.mpr (fun b => isEmptyElim b)) (fun b => isEmptyElim b)
    (fun b => isEmptyElim b) ind (fun b => isEmptyElim b)
  refine ⟨n, Z, H, e, (fun b => isEmptyElim b), he, hbase,
    (fun b => (hn b).2), ?_⟩
  exact continuous_iff_continuousAt.mpr (fun b => isEmptyElim b)

end IndexTheory.FredholmOrientation.ActualField

#lint- only unusedArguments simpNF checkType synTaut
