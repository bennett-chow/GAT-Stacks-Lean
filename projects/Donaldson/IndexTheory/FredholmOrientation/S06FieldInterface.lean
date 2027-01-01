import IndexTheory.FredholmOrientation.ActualField
import IndexTheory.Index.UniversalCircle4
import Mathlib.Tactic.Linter

/-! The generic upstairs R5 interface requested by Pro at 67c3e1fad.
No witness atlas, quotient model, or globally regular value is an input.
The equation fiber is written literally to avoid importing atlas code. -/

noncomputable section

namespace IndexTheory.FredholmOrientation.S06FieldInterface

open Set Topology Bundle IndexTheory.Index
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The exact owner field package, with the index bookkeeping forgotten. -/
def ContinuousKernelOrientation {B : Type*} [TopologicalSpace B]
    (A : B → P × E →L[ℝ] F × Z) : Prop :=
  ∃ (n : ℕ) (ZK : VectorBundleCore ℝ B (Fin n → ℝ) B)
    (eK : ∀ b, (Fin n → ℝ) ≃L[ℝ] (A b).ker)
    (HK : ZK.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal A)
    (oK : ∀ b, Orientation ℝ (A b).ker (Fin n)),
    (∀ z, (HK z).val.1 = z.1) ∧
    (∀ b v, (HK ⟨b, v⟩).val.2 = (eK b v : P × E)) ∧
    Continuous (GivenKernelOrientationSection.sectionRay A ZK eK (by simp) oK)

theorem of_actual {B : Type*} [TopologicalSpace B]
    (A : B → P × E →L[ℝ] F × Z) (ind : ℤ) (h : ActualField.Exists A ind) :
    ContinuousKernelOrientation A := by
  obtain ⟨n, V, H, e, o, he, hb, _, hc⟩ := h
  exact ⟨n, V, e, H, o, hb, he, hc⟩

/-- The literal original equation fiber; definitionally the owner's equationFiber. -/
def equationFiber (G : P × E → F) (f : P × E → Z) (η : Z) : Set (P × E) :=
  {x | G x = 0 ∧ f x = η}

/-- A field on an ambient open neighborhood intersected with the same fiber.
Only the supplied compact set is required to be regular. -/
def KernelOrientationNear [NormedSpace ℂ E]
    (G : P × E → F) (f : P × E → Z) (u : E) (η : Z) : Prop :=
  ∀ K : Set (P × E), IsCompact K → K ⊆ equationFiber G f η →
    (∀ x ∈ K, u + x.2 ≠ 0) →
    (∀ (z : Circle) x, x ∈ K → UniversalCircle4.shiftCircle u z x ∈ K) →
    (∀ x ∈ K, Function.Surjective ((fderiv ℝ G x).prod (fderiv ℝ f x))) →
    ∃ O : Set (P × E), IsOpen O ∧ K ⊆ O ∧
      (∀ x ∈ O ∩ equationFiber G f η, u + x.2 ≠ 0) ∧
      (∀ (z : Circle) x, x ∈ O ∩ equationFiber G f η →
        UniversalCircle4.shiftCircle u z x ∈ O) ∧
      ContinuousKernelOrientation
        (fun x : ↥(O ∩ equationFiber G f η) =>
          (fderiv ℝ G x.val).prod (fderiv ℝ f x.val))

end IndexTheory.FredholmOrientation.S06FieldInterface

#lint- only unusedArguments simpNF checkType synTaut
