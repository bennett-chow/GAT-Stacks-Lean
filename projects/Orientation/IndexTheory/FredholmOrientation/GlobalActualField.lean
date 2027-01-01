import IndexTheory.FredholmOrientation.GlobalField
import IndexTheory.FredholmOrientation.ActualField
import Mathlib.Tactic.Linter

/-! Export the arbitrary-base complex-reference construction through the
consumer's exact whole-kernel field interface. The rank is derived from the
original complex Fredholm index and the actual real perturbation dimension. -/

noncomputable section
set_option Elab.async false

namespace IndexTheory.FredholmOrientation.GlobalActualField

open Module Set Topology IndexTheory.Index
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology

variable {B E F W : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The genuine whole-kernel field on an arbitrary base, including the empty
base. This existential facade selects one orientation of W; the underlying
`GlobalField.of_reference` package works for every orientation of that W. -/
theorem of_reference
    (D : B → E →L[ℂ] F) (C : B → W →L[ℝ] F)
    (U : Submodule ℂ F) [FiniteDimensional ℂ U]
    (R : B → F →L[ℝ] E × W) (S : B → F →L[ℂ] E × U)
    (hR : ∀ x, (((D x).restrictScalars ℝ).coprod (C x)).comp (R x) =
      ContinuousLinearMap.id ℝ F)
    (hS : ∀ x, (FiniteComplexStabilizer.complexAugmented U (D x)).comp (S x) =
      ContinuousLinearMap.id ℂ F)
    (hD : Continuous D) (hC : Continuous C) (hf : ∀ x, (D x).IsFredholm)
    (ind : ℤ) (hi : ∀ x, (D x).toLinearMap.index = ind) :
    ActualField.Exists (fun x => ((D x).restrictScalars ℝ).coprod (C x))
      (2 * ind + finrank ℝ W) := by
  obtain ⟨hA, m, n, r, s, b, ub, l, w, j, hc⟩ :=
    GlobalField.of_reference D C U R S hR hS hD hC hf ind hi
  let A := fun x => ((D x).restrictScalars ℝ).coprod (C x)
  let e := fun x => (b x).equivFunL.symm
  let Z := StabilizedKernelAtlas.core A hA R hR e
  let H := StabilizedKernelAtlas.totalHomeomorph A hA R hR e
  let o := GlobalKernelOrientation.field D C U R S hR hS b ub l w j w.orientation
  refine ⟨m, Z, H, e, o, ?_, ?_, ?_, ?_⟩
  · exact StabilizedKernelAtlas.totalHomeomorph_fiber A hA R hR e
  · exact StabilizedKernelAtlas.totalHomeomorph_base A hA R hR e
  · intro x
    have hb : finrank ℝ (A x).ker = m := by simpa using finrank_eq_card_basis (b x)
    rw [← hb]
    exact (UniformStableRanks.real_rank (D x) (C x) U (R x) (S x) (hR x) (hS x) (hf x)).trans
      (by rw [hi x])
  · exact hc w.orientation

end IndexTheory.FredholmOrientation.GlobalActualField

#lint- only unusedArguments simpNF checkType synTaut
