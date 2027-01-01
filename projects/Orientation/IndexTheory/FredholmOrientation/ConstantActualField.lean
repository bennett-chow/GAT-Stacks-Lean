import IndexTheory.FredholmOrientation.RegularActualField
import IndexTheory.Index.RegularFredholmKernelBundle
import Mathlib.Tactic.Linter

/-! A nonvacuity producer for constant regular Fredholm families, with the
same actual-kernel topology and the original analytic index. -/

noncomputable section
set_option Elab.async false

namespace IndexTheory.FredholmOrientation.ConstantActualField

open Module Bundle IndexTheory.Index
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology

variable {B E F : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The constant family over every base, including an empty base or a point,
has a genuine continuous field. No field witness is an input. -/
theorem of_regular (A : E →L[ℝ] F) (hFred : A.IsFredholm)
    (hreg : Function.Surjective A) :
    RegularActualField.Exists (fun _ : B => A) A.toLinearMap.index := by
  apply RegularActualField.of_regular _ continuous_const (fun _ => hFred) (fun _ => hreg)
  cases isEmpty_or_nonempty B with
  | inl hb =>
    let := hb
    exact ActualField.of_empty _ _
  | inr hb =>
    obtain ⟨n, Z, H, e, he, hbase, hn⟩ := RegularFredholmKernelBundle.of_family
      (fun _ : B => A) continuous_const (fun _ => hFred) (fun _ => hreg)
      A.toLinearMap.index (fun _ => rfl)
    let k := e hb.some
    let o₀ := (Pi.basisFun ℝ (Fin n)).orientation
    let o := Orientation.map (Fin n) k.toLinearEquiv o₀
    refine ⟨n, Z, H, e, (fun _ => o), he, hbase, (fun b => (hn b).2), ?_⟩
    apply continuous_iff_continuousAt.mpr
    intro b
    exact GivenKernelOrientationSection.continuousAt_of_frame
      (fun _ : B => A) Z e (by simp) H hbase he id continuous_id b
      (fun _ => k) continuous_const (fun _ => o) o₀ (fun _ => rfl)

end IndexTheory.FredholmOrientation.ConstantActualField

#lint- only unusedArguments simpNF checkType synTaut
